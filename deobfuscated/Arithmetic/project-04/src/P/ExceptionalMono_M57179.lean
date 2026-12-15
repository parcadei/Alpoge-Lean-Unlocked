module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open NumberField w_arith.V w_arith.V.EffectiveForm_1 ProperIntegralVariety

namespace valuation_growth_reduction

theorem exceptional_mono_1 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem map_inv_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [FieldValuedPoint.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem bound_factorial_growth_mono (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
    {a b : ℕ} (h : a ≤ b) : w.bound (counting_profile_condition_factorial a) ≤ w.bound (counting_profile_condition_factorial b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : counting_profile_condition_factorial b = counting_profile_condition_factorial a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (counting_profile_condition_factorial a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem exists_row_mem_valuation_subring (hC : exists_valuation_center_1) {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k}
    {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    rationals_and_tuple_mem_valuation_subring.mem_of_mem_adjoin (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.exists_derivation_test_family i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev reconstruction_field {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) :
    FinitelyIndexedField where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem independent_germ_family_bound {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end valuation_growth_reduction

open valuation_growth_reduction in
theorem valuation_growth_reduction_holds : valuation_growth_reduction := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P h_loc_16544
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hG)
  have h₁ : g ≤ G g := prime_power_window_bounds_1 hG g
  have h₂ : G g ≤ G (G g) := prime_power_window_bounds_1 hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, h_loc_3506, hz⟩ := hP k V q s 𝒜 F P (h_loc_16544 0)
  have h_loc_16103 : 𝒜.Pol_100 (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => exceptional_mono_1 (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ h_loc_16103 with hex | hgen
  · exact Or.inl (exceptional_mono_1 h₄ hex)
  refine Or.inr fun w i h_loc_2824 j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.value_1 (𝒜.t i j))
  have hinv : ∀ i, Alg_102 (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (reconstruction_field 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (independent_germ_family_bound 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (reconstruction_field 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := exists_row_mem_valuation_subring hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (counting_profile_condition_factorial (G (G g))) := ((hL F).2.1 w _ 1).1
  have com_102 : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    map_inv_of_mem z (hgen _ (exceptional_mono_1 (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (exceptional_mono_1 h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.value_1 (𝒜.t i₀ (φ i₀))) ≤ w.bound (counting_profile_condition_factorial (G (G g))) := by
    obtain ⟨-, h_loc_12462, house_nonneg_1, -⟩ := (hL F).1 w (P.value_1 (𝒜.t i₀ (φ i₀))) 0
    rw [com_102, h_loc_3506, h_loc_12462] at hi₀
    rcases house_nonneg_1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (h_loc_2824.2 i₀ (h_loc_16544 i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (bound_factorial_growth_mono hL w h₃)

end w_arith.MonotoneChainCompleteness
