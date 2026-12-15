# Bijection Maps (`ident_map.tsv` & `module_map.tsv`)

- `ident_map.tsv`: Tab-separated 1-to-1 bijection (`obfuscated_ident<TAB>clean_ident`, `282,309` distinct keys → `282,309` distinct values).
- `module_map.tsv`: Tab-separated 1-to-1 bijection (`obfuscated_module<TAB>clean_module`, `35,420` distinct keys → `35,420` distinct values).

GitHub Release `v1.0.0` contains `17` attachments (`~245 MB` total): `14` untouched upstream MIT tarballs (`~225 MB`), `tarballs.sha256` (byte-identical to `receipts/mit_tarballs.sha256`), `symbol_map.sqlite.zst`, and `alpoge_dag.sqlite.zst`.

## Quick Uniqueness Check (Pure Python)
```python
from pathlib import Path
for name in ("ident_map.tsv", "module_map.tsv"):
    pairs = [ln.split("\t") for ln in Path(name).read_text(encoding="utf-8").splitlines()]
    ks, vs = [p[0] for p in pairs], [p[1] for p in pairs]
    assert len(ks) == len(set(ks)) == len(set(vs)), f"{name} is not bijective!"
    print(f"{name}: {len(pairs):,} 1-to-1 entries verified.")
```
