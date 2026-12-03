/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor.Basic
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor.Observer

/-!
# Good-prefix invariants for rate-only `D2SQuery`

A good raw prefix has exact hash/permutation lookup tables and cache entries with retained
forward origins. The raw query state stays lightweight; these certificates are proof data
used by Lemma 5.8 and Claim 5.24. `Basic` defines the states and pure transition laws;
`Observer` proves table exactness and cache preservation. The handler-independent supported
successor certificate is in `D2SRateOnlyMonitor.RawStep`.
-/
