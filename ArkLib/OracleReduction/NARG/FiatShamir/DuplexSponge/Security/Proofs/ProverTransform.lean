/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform.Query
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform.D2SAlgo
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform.RateOnly

/-!
# Prover transformation

The prover translation of [CO25, §5.4] uses `SaltCodec` from `FiatShamir/Codec.lean`
to encode sponge salts in the canonical Fiat–Shamir salt space.

- `ProverTransform.Query` — the `D2SQuery` state, samplers, branch handlers and step.
- `ProverTransform.D2SAlgo` — the codec bridge, `D2SAlgo`, and query counting.
- `ProverTransform.RateOnly` — rate-only step normal forms (Claim 5.24).
-/
