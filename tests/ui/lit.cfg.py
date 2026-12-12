from pathlib import Path
from shlex import quote

from lit.formats import ShTest

config.name = "nanorust-ui"
config.test_format = ShTest()
config.suffixes = [".rs", ".nir"]
config.excludes = ["Inputs"]
config.test_source_root = str(Path(__file__).resolve().parent)
config.test_exec_root = lit_config.params["exec_root"]

for name, param in [
    ("%rustc", "rustc"),
    ("%nanorust-ir", "ir"),
    ("%nanorust", "driver"),
    ("%FileCheck", "filecheck"),
    ("%llvm-objdump", "objdump"),
]:
    config.substitutions.append((name, quote(lit_config.params[param])))

backend = quote("-Zcodegen-backend=" + lit_config.params["backend"])
config.substitutions.append(("%backend", backend))
