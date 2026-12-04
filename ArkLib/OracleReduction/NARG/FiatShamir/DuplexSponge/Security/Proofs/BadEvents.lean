/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.Core
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.ForkTime

/-!
# DSFS bad events

Public façade for the [CO25, §5.6] bad-event definitions and their proved deterministic
consequences:

- `BadEvents.Core`: Definitions 5.5–5.7 and 5.9, the BackTrack toolbox, Definition 5.11, and
  Lemmas 5.10 and 5.12.
- `BadEvents.ForkTime`: Definitions 5.13 and 5.15, and Lemmas 5.14 and 5.16.
-/
