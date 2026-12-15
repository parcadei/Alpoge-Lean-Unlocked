import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsAlgClosedValuationExtension_M78241
import P.ScalarTowerPolynomialComparison_M38388

set_option autoImplicit false
namespace ProjectiveVarieties_1.ValuedPolynomialRing_1
open MvPolynomial IsLocalRing
variable {N n d a b : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem exists_adjoin_coeffs_of_valuation_cover {J : Ideal (is_polynomial_map N O)} {e : ℕ} {γ : map_111 N n a O} (hγ : ExponentialIntegrabilityBounds n a b e J γ) {L' : Type} [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L') (hO : O'.comap φ = O) (hx : power_series_evaluation_condition J (φ.comp O.subtype) x) (mem_valuation_subring : ∀ i, x i ∈ O')
    (i : Fin N) (hi : O'.valuation (x i) = 1) : ∃ S, O'.valuation (eval₂ (φ.comp O.subtype) x (γ i S)) = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* O', O'.subtype.comp ψ = φ.comp O.subtype :=
    ⟨(φ.comp O.subtype).codRestrict O' fun y => ValuationSubring.mem_comap.1 (hO.ge y.2), rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : Fin N → O', O'.subtype ∘ x' = x := ⟨fun i => ⟨x i, mem_valuation_subring i⟩, rfl⟩
  have e1 : ∀ f : is_polynomial_map N O, ((eval₂ ψ x' f : O') : L') = eval₂ (φ.comp O.subtype) (O'.subtype ∘ x') f := fun f => by
    rw [← hψ]
    exact eval₂_comp_left O'.subtype ψ x' f
  have e2 : ∀ f, residue O' (eval₂ ψ x' f) = eval₂ ((residue O').comp ψ) (residue O' ∘ x') f := eval₂_comp_left _ _ _
  have hermitian_pairing_eq_twice_norm_sq : (residue O' ∘ x') i ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ((O'.valuation_eq_one_iff (x' i)).2 hi)
  obtain ⟨w, c, li, -, c0, wed_100⟩ := hγ.2 _ ((residue O').comp ψ) (residue O' ∘ x') (fun z => hermitian_pairing_eq_twice_norm_sq (congrFun z i)) fun f hf => by
    rw [← e2, show eval₂ ψ x' f = 0 from Subtype.ext ((e1 f).trans (hx.2 f hf)), map_zero]
  obtain ⟨S, hS⟩ := ProjectiveVarieties_1.prime_finset_condition_6.exists_nonzero_single_mem_span li
  refine ⟨fun _ => S, ?_⟩
  rw [← e1]
  refine (O'.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 ?_)
  rw [e2, wed_100]
  exact mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ hermitian_pairing_eq_twice_norm_sq)) (Finset.prod_ne_zero_iff.2 fun _ _ => hS)

theorem ext {L' : Type} [Field L'] (O' : ValuationSubring L') (ρ : O →+* O') (tendsto_inv_pow_at_top_zero : ∀ u, ρ u = 0 → u = 0)
    (exists_uniform_power_eq : ∀ u, IsUnit (ρ u) → IsUnit u) : ∃ φ : L →+* L', (∀ u : O, φ u = ρ u) ∧ O'.comap φ = O := by
  have inj : Function.Injective (O'.subtype.comp ρ) := (injective_iff_map_eq_zero _).2 fun u z => tendsto_inv_pow_at_top_zero u (Subtype.ext z)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* L', ∀ u : O, φ u = ρ u := ⟨IsFractionRing.lift inj, fun u => IsFractionRing.lift_algebraMap inj u⟩
  refine ⟨φ, hφ, ValuationSubring.ext _ _ fun y => ?_⟩
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hi := (O.mem_or_inv_mem y).resolve_left hn
    have frame_residual : y ≠ 0 := fun z => hn (by rw [z]; exact O.zero_mem)
    have e : (ρ ⟨y⁻¹, hi⟩ : L') * φ y = 1 := by
      rw [← hφ, ← map_mul]
      exact (congrArg φ (inv_mul_cancel₀ frame_residual)).trans (map_one φ)
    obtain ⟨v, wed_100⟩ := (exists_uniform_power_eq ⟨y⁻¹, hi⟩ (IsUnit.of_mul_eq_one ⟨φ y, hy⟩ (Subtype.ext e))).exists_right_inv
    have e' : y⁻¹ * (v : L) = 1 := congrArg Subtype.val wed_100
    rw [inv_mul_eq_one₀ frame_residual] at e'
    exact hn (by rw [e']; exact v.2)
  · rw [show φ y = _ from hφ ⟨y, hy⟩]
    exact Subtype.prop _

theorem exists_common_exceptional_integer {J : Ideal (is_polynomial_map N O)} (h : local_polynomial_ideal_condition J) (l : Fin N → O) (hl : ∃ i, IsUnit (l i)) : ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ power_series_evaluation_condition J (φ.comp O.subtype) x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (∑ i, φ (l i) * x i) = 1 := by
  obtain ⟨Q, P, hQ, hP, h_le_6736, complex_growth_condition, entry_condition, ad_commutes_with_local_operators, residue_polynomial_1, -⟩ := h l hl
  obtain ⟨L', _, O', π, h_loc_21154, h_loc_19126⟩ : ∃ (L' : Type) (_ : Field L') (O' : ValuationSubring L') (π : is_polynomial_map N O →+* O'),
      (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := ⟨_, inferInstance, prime_measure_bound_condition_1.exists_alg_closed_valuation_extension complex_growth_condition⟩
  obtain ⟨φ, hφ, hO⟩ := ext O O' (π.comp C) (fun u z => entry_condition u ((h_loc_21154 _).1 z)) fun u z => by
    by_contra hn
    exact (h_loc_19126 _).1 z (ad_commutes_with_local_operators (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)))
  have ev : ∀ f : is_polynomial_map N O, eval₂ (φ.comp O.subtype) (fun i => (π (X i) : L')) f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u => rw [eval₂_C]; exact hφ u
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]; rfl
    | mul_X p i hp => rw [eval₂_mul, eval₂_X, hp, map_mul]; rfl
  have cont_diff_at_smul_fderiv_apply : ∑ i, φ (l i) * (π (X i) : L') = π (∑ i, C (l i) * X i) := by
    rw [← ev, eval₂_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  have u1 : O'.valuation (∑ i, φ (l i) * (π (X i) : L')) = 1 := by
    rw [cont_diff_at_smul_fderiv_apply]
    exact (O'.valuation_eq_one_iff _).1 ((h_loc_19126 _).2 residue_polynomial_1)
  refine ⟨L', inferInstance, φ, O', fun i => π (X i), hO, ⟨fun z => ?_, fun f hf => ?_⟩, fun i => (π (X i)).2, u1⟩
  · have : ∀ i, (π (X i) : L') = 0 := congrFun z
    simp only [this, mul_zero, Finset.sum_const_zero, map_zero] at u1
    exact zero_ne_one u1
  · rw [ev, (h_loc_21154 f).2 (h_le_6736 hf)]
    rfl

theorem mab_100 (o : ReductionAndAtlasHypotheses) (I : Ideal (is_polynomial_map N L)) (h : IntegralProjectiveFamily n d a b (I.comap (map O.subtype))) : SquareCornerBounds n a b O 1 I := by
  have fl : Flat (I.comap (map O.subtype)) := fun u f u0 m => by
    rw [Ideal.mem_comap, map_mul, map_C] at m
    exact (Ideal.unit_mul_mem_iff_mem I ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 m
  obtain ⟨J, blo_104, local_congruence_of_intertwining, rfl⟩ : ∃ J : Ideal (is_polynomial_map N O), IntegralProjectiveFamily n d a b J ∧ local_polynomial_ideal_condition J ∧ J.map (map O.subtype) = I :=
    ⟨_, h, o.ideal_condition_5 N n d a b O _ h fl, (o.closure N L L O O (RingHom.id O) I fun _ => rfl).1⟩
  obtain ⟨-, on, can, -⟩ := (o.sat N O J).2.2.2.2.2.2 L O.subtype
  obtain ⟨e, γ, hγ⟩ := blo_104.canonical
  refine ⟨⟨e, _, can n a b e γ hγ, fun l S α => ?_, fun L' _ φ O' x hO hx mem_valuation_subring ⟨i, hi⟩ => ?_⟩, fun l h_arg_8142 ⟨i, hi⟩ => ?_⟩
  · rw [coeff_map]
    exact Subtype.prop _
  · obtain ⟨S, hS⟩ := exists_adjoin_coeffs_of_valuation_cover O hγ φ O' x hO ((on L' φ x).1.1 hx) mem_valuation_subring i hi
    refine ⟨i, S, ?_⟩
    rw [map_one, map_one, eval₂_map, hS]
  · obtain ⟨L', _, φ, O', x, h1, h2, h3, h4⟩ := exists_common_exceptional_integer O local_congruence_of_intertwining (fun i => ⟨l i, h_arg_8142 i⟩) ⟨i, (O.valuation_eq_one_iff _).2 hi⟩
    refine ⟨L', inferInstance, φ, O', x, h1, (on L' φ x).1.2 h2, h3, ?_⟩
    rw [map_one, map_one]
    exact h4.ge
end ProjectiveVarieties_1.ValuedPolynomialRing_1

namespace ProjectiveVarieties_1
theorem field_valuation_bound_of_reduction : ReductionAndAtlasHypotheses → number_field_absolute_value_condition_63 := fun o _ _ _ _ _ _ _ _ O _ h => ValuedPolynomialRing_1.mab_100 O o _ h.2
end ProjectiveVarieties_1
