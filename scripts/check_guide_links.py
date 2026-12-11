#!/usr/bin/env python3
"""Check the links of REFEREE_GUIDE.md and README.md into the repository.

Every relative link `[text](path#L123)` must point to an existing file and line.  If the link
text is a single code span such as `Main.theoremA_linear`, the name after the last dot must occur
on that line (so that the links stay correct when the sources change)."""
import os, re, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
link = re.compile(r"\[([^\]]+)\]\(([^)#\s]+)(?:#L(\d+))?\)")
errors, count = [], 0
for doc in ["REFEREE_GUIDE.md", "README.md"]:
    text = open(os.path.join(root, doc), encoding="utf-8").read()
    for label, target, line in link.findall(text):
        if re.match(r"[a-z]+://|mailto:", target):
            continue
        count += 1
        path = os.path.join(root, target)
        if not os.path.exists(path):
            errors.append(f"{doc}: {target} does not exist")
            continue
        if not line:
            continue
        lines = open(path, encoding="utf-8").read().split("\n")
        n = int(line)
        if n < 1 or n > len(lines):
            errors.append(f"{doc}: {target}#L{n} is out of range")
            continue
        m = re.fullmatch(r"`([^`]+)`", label.strip())
        if m:
            ident = m.group(1).split(".")[-1]
            if ident not in lines[n - 1]:
                errors.append(f"{doc}: `{m.group(1)}` not found at {target}#L{n}: {lines[n-1].strip()[:80]}")
if errors:
    print("\n".join(errors))
    sys.exit(1)
print(f"{count} links checked")
