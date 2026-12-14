#!/usr/bin/env python3
"""Source guard: placeholders, root coverage and import boundary.

Usage: check_sources.py [ROOT [LIBRARY [EXEMPT ...]]]   (exit 1 on any finding)

EXEMPT files skip the placeholder check only, e.g. a registry `Challenge.lean`
whose statement deliberately ends in `sorry`.
"""

import os
import re
import sys

# Mathlib and its own dependencies plus geomnum; downstream projects stay out.
BASE_IMPORT_ROOTS = {
    "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Mathlib", "Geomnum",
}
PLACEHOLDER = re.compile(r"(?<![\w.'!?])(sorry|admit|axiom)(?![\w'!?])")


def strip_comments(text):
    """Blank out comments and string literals, keeping line numbers."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif two == "/-":
            depth, i = 1, i + 2
            out.append("  ")
        elif two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""' + "\n" * text.count("\n", i, j))
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def lean_files(root):
    for base, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if not d.startswith("."))
        for name in sorted(files):
            if name.endswith(".lean"):
                path = os.path.join(base, name)
                yield os.path.relpath(path, root).replace(os.sep, "/")


def imports(code):
    return re.findall(r"^import\s+([\w.]+)", code, re.MULTILINE)


def check(root, library="Geomnum", exempt=()):
    allowed = BASE_IMPORT_ROOTS | {library}
    findings = []
    codes = {}
    for rel in lean_files(root):
        with open(os.path.join(root, rel), encoding="utf-8") as f:
            codes[rel] = strip_comments(f.read())
    for rel, code in codes.items():
        for m in () if rel in exempt else PLACEHOLDER.finditer(code):
            line = code.count("\n", 0, m.start()) + 1
            findings.append(f"{rel}:{line}: {m.group(1)}")
        for mod in imports(code):
            if mod.split(".")[0] not in allowed:
                findings.append(f"{rel}: imports {mod} outside the allowed roots")
    root_imports = set(imports(codes.get(f"{library}.lean", "")))
    for rel in codes:
        if rel.startswith(f"{library}/"):
            mod = rel[: -len(".lean")].replace("/", ".")
            if mod not in root_imports:
                findings.append(f"{rel}: not imported by {library}.lean")
    return findings


def main():
    args = sys.argv[1:]
    findings = check(args[0] if args else ".", args[1] if len(args) > 1 else "Geomnum",
                     tuple(args[2:]))
    for finding in findings:
        print(finding)
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
