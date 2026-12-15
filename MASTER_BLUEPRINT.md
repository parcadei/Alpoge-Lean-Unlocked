# Master Architectural Blueprint

This document summarizes the module structure and cross-project dependency sharing across all 15 projects in the Alpöge–Anonymous–Claude Lean `v4.34.1` arithmetic formalization (`Mathlib d13f23b7`).

## Cross-Project Deduplication Summary

Across all `15` projects, the raw archive contains **`100,481` `.lean` files (`14,588,931` lines)** which deduplicate by SHA-256 to **`39,600` unique modules (`6,004,532` lines, `2.54×` sharing)**:

| Layer | Unique Modules (by SHA-256) | Architectural Role |
| :--- | ---: | :--- |
| `src/R/` | `498` | Shared algebraic geometry & scheme-theoretic infrastructure reused identically across `5` geometric projects (`project-01`, `02`, `04`, `05`, `09`). |
| `src/Q/` | `119` | Shared number-field, height, Witt-vector, and polynomial bound library across `62` module paths (`119` distinct SHA-256 contents across variants). |
| `src/P/` | `38,859` | Proof modules across `34,860` module paths building up to each `Statements/*Proved*.lean` entry point. |
| `src/Statements/` | `107` | `41` public conjecture statements + `10` `*Definitions.lean` bridges + `56` proof export wrappers. |
| `src/Main*.lean` | `17` | `14` `Main.lean` + `3` `Main2.lean` project root entry modules. |
| **Total** | **`39,600`** | Exact SHA-256 deduplicated module count across all `100,481` `.lean` files (`2.54×` sharing). |

## Project Index

| Project | `.lean` Modules | Proved Targets |
| :--- | ---: | ---: |
| `project-01` | 13,129 | 6 |
| `project-02` | 11,459 | 5 |
| `project-03` | 8,043 | 9 |
| `project-04` | 7,806 | 4 |
| `project-05` | 7,093 | 5 |
| `project-06` | 6,154 | 3 |
| `project-07` | 4,787 | 4 |
| `project-08` | 4,667 | 3 |
| `project-09` | 4,236 | 1 |
| `project-10` | 4,077 | 2 |
| `project-11` | 3,435 | 5 |
| `project-12` | 3,283 | 1 |
| `project-13` | 3,176 | 2 |
| `project-zeros` | 6,525 | 4 |
| `project-zilber-pink` | 12,611 | 2 |

For full cross-project SHA-256 deduplication tables and module-level import edges, see `alpoge_dag.sqlite.zst` attached to **GitHub Release `v1.0.0`**.
