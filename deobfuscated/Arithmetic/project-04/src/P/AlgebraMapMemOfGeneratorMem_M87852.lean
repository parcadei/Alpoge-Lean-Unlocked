module
public import P.ExistsSectionDerivativeMatrix_M69096
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry Module IsLocalRing w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace finite_place_condition_1

private theorem algebra_map_mem_of_generator_mem {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsIntegral.isIntegral c).isAlgebraic
  obtain ⟨y, hy, hyc⟩ := hc.exists_integral_multiple
  have wed_100 : O.valuation.Integers O :=
    { hom_inj := Subtype.coe_injective
      map_le_one := O.valuation_le_one
      exists_of_le_one := fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).mp h⟩, rfl⟩ }
  have h1 : IsIntegral O (algebraMap k K (y • c)) :=
    (hyc.map (IsScalarTower.toAlgHom ℤ k K)).tower_top
  have h2 : algebraMap k K (y • c) ∈ O :=
    (O.valuation_le_one_iff _).mp (wed_100.isIntegral_iff_v_le_one.mp h1)
  have h3 : (((y : ℚ)⁻¹ : ℚ) : K) ∈ O := hO _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hy' : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy
  have : algebraMap k K c = (((y : ℚ)⁻¹ : ℚ) : K) * algebraMap k K (y • c) := by
    rw [zsmul_eq_mul, map_mul, map_intCast, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hy', one_mul]
  rw [this]
  exact mul_mem h3 h2

private theorem adjoin_mem_of_generators_mem {k K : Type} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K)
    {s : ℕ} (t : Fin s → K) (hk : ∀ c : k, algebraMap k K c ∈ O) (ht : ∀ j, t j ∈ O) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range t)) : f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ht j
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end finite_place_condition_1

open finite_place_condition_1 in
theorem exists_integral_plucker_multiple : finite_place_condition_1 := by
  intro h_loc_11925 h_arg_1597 h_loc_3995 k _ _ V U s t K ω κ O hU ht hK hκ hO
  obtain ⟨x, hxU, -, O', h_subset_106, hdom⟩ := h_loc_11925 k V U O hU fun f hf =>
    adjoin_mem_of_generators_mem O t (algebra_map_mem_of_generator_mem O hO.1) hO.2 ((ht f).mp hf)
  obtain ⟨I, -, hI⟩ := h_arg_1597 k V U s t x ht hxU
  have h_loc_13370 : ∀ j, formal_series_relation x (t j) := fun j =>
    (ht (t j)).mpr (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun l => h_loc_13370 (I l)
  have complex_function_pairing : top_form_regular_at x (κ⁻¹ • ω) := by
    rw [hK.2]
    have h := (hκ x hxU).2.2
    rwa [inv_div, div_eq_mul_inv, mul_comm] at h
  obtain ⟨T, c, z, hc, hz, hω⟩ := complex_function_pairing
  choose c' hc' using hc
  choose z' hz' using hz
  obtain ⟨σ, hσ⟩ := h_loc_3995 k V.K (V.X.presheaf.stalk x) V.dim y (fun a => by
      obtain ⟨e, he, hD⟩ := hI (algebraMap _ V.K a) ⟨a, rfl⟩
      choose e' lie_bracket_eq_zero_of_ne using he
      exact ⟨e', by simp only [lie_bracket_eq_zero_of_ne, hy, hD]⟩) T c' z'
  refine ⟨I, algebraMap _ V.K σ, h_subset_106 (hdom.1 σ), ?_⟩
  rw [hω]
  simpa only [plucker_coordinates, hc', hz', hy, Function.comp_def] using hσ

end w_arith.MonotoneChainCompleteness
