#!/usr/bin/env python3
"""Make a Lean package of this repository buildable outside the author's machine.

    python3 tools/outside_build.py lean-lorentz      # then: cd lean-lorentz && lake exe cache get && lake build

The packages built on `lean-causal` pin it by a commit of the author's private repository, at a local path, which nobody else has. This
script replaces this pin by the folder `lean-causal` of the same checkout (`../lean-causal`), in `lakefile.toml` and in
`lake-manifest.json`; nothing else changes, and mathlib stays at its pin. It is for a copy of the public repository
(LBrunswic/MathAtlas), and it is never run in the author's own checkout. It is tested for `lean-lorentz`. A package with an older pin (`lean-gx`) may not compile
against the present `lean-causal`.
"""
import json
import os
import re
import sys

HUB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIN = re.compile(r'(\[\[require\]\]\nname = "Causal"\n)git = "[^"]*"\nrev = "[^"]*"\nsubDir = "lean-causal"\n')


def rewrite(package):
    lakefile, manifest = (os.path.join(package, n) for n in ("lakefile.toml", "lake-manifest.json"))
    with open(lakefile) as f:
        text, n = PIN.subn(r'\1path = "../lean-causal"\n', f.read())
    if n != 1:
        raise SystemExit("outside_build: %s has no pin of lean-causal (or it is already a path)" % lakefile)
    with open(manifest) as f:
        data = json.load(f)
    found = [i for i, p in enumerate(data["packages"]) if p["name"] == "Causal"]
    if len(found) != 1:
        raise SystemExit("outside_build: %s does not list Causal once" % manifest)
    data["packages"][found[0]] = {"type": "path", "scope": "", "name": "Causal", "manifestFile": "lake-manifest.json",
                                  "inherited": False, "dir": "../lean-causal", "configFile": "lakefile.toml"}
    with open(lakefile, "w") as f:
        f.write(text)
    with open(manifest, "w") as f:
        json.dump(data, f, indent=1)
        f.write("\n")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    rewrite(os.path.join(HUB, sys.argv[1]))
    print("outside_build: %s now uses ../lean-causal" % sys.argv[1])
