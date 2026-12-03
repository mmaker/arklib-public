/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyFinal

/-!
# Indistinguishability of hybrids 3 and 4

The proof uses the direct rate-only verifier walk in `RateOnlyFinal`.

`hyb3_hyb4_indistinguishability` is the compatibility export with the weaker bound
`hyb3Hyb4GlobalBound`; [CO25, Claim 5.24] is `hyb3_hyb4_indistinguishability_quadratic`.
Its proof term is the direct
rate-only theorem; `hyb3_hyb4_indistinguishability_rate_only` remains available as the
implementation-specific audit name.
-/

@[expose] public section

namespace DuplexSpongeFS.KeyLemma

/-- Alias of `hyb3_hyb4_indistinguishability_rate_only`, with the weaker bound
`hyb3Hyb4GlobalBound`. -/
alias hyb3_hyb4_indistinguishability := hyb3_hyb4_indistinguishability_rate_only

end DuplexSpongeFS.KeyLemma
