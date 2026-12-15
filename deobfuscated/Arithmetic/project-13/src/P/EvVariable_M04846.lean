import P.PolynomialSizeBounds_M30886
import P.SmallRangeSequence_M34219
import P.DegreeBudgetBounds_M11819
import P.SpanPowLeSpanPowers_M32066
import P.BoundedAdjoinMono_M82122
import P.EvalMonomialMemWeightFiltration_M27795
import P.GaloisModelCoefficientBound_M04966

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace witt_complexity_transfer

variable {p : ℕ} {K : Type} [Field K]

theorem eval_frobenius_scaling [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittCoordinateLift.map, WittVector.map_coeff]

theorem ev_eq_of_truncate_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : WittCoordinateLift p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem truncate_witt_eval_congr [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : WittCoordinateLift p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (witt_vector_mv_polynomial_eval p K z P) = WittVector.truncate n (witt_vector_mv_polynomial_eval p K z' P) := by
  unfold witt_vector_mv_polynomial_eval
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem map_witt_polynomial_eval_1 [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : WittCoordinateLift p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (witt_vector_mv_polynomial_eval p K z P) = witt_vector_mv_polynomial_eval p K (WittCoordinateLift.map f.toRingHom z) P := by
  unfold witt_vector_mv_polynomial_eval
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ev_variable {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittCoordinateLift p ι S) (v : RelationTerm dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_eval_universal_witt [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittCoordinateLift p ι S) (l : ι) :
    WittVector.truncate n
        (WittCoordinateLift.map (ev K (fun _ : ι => n) z).toRingHom (exists_universal_support_polynomial p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, WittCoordinateLift.map, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, j.2,
    dite_true]
  exact ev_variable _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def analytic_coordinate_data : AnalyticCoordinateData K n α := (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0

abbrev evaluation_index_type : Type := Localization.Away (analytic_coordinate_data p K n den)

def mapped_polynomial_witt_lift : WittCoordinateLift p α (evaluation_index_type p K n den) :=
  WittCoordinateLift.map (IsScalarTower.toAlgHom K (AnalyticCoordinateData K n α) (evaluation_index_type p K n den)).toRingHom
    (exists_universal_support_polynomial p (fun _ : α => n) K)

theorem witt_denominator_constant_coeff :
    (witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) den).coeff 0 =
      algebraMap _ (evaluation_index_type p K n den) (analytic_coordinate_data p K n den) := by
  rw [mapped_polynomial_witt_lift, ← map_witt_polynomial_eval_1, WittVector.map_coeff]
  rfl

def distinguished_witt_unit [CharP (evaluation_index_type p K n den) p] : (WittVector p (evaluation_index_type p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (analytic_coordinate_data p K n den)).unit)
    (A := witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) den) (by
      rw [witt_denominator_constant_coeff, IsUnit.unit_spec])

def sum_variables_witt_coordinate_lift [CharP (evaluation_index_type p K n den) p] : WittCoordinateLift p (α ⊕ β) (evaluation_index_type p K n den) :=
  Sum.elim (mapped_polynomial_witt_lift p K n den) fun l =>
    ↑(distinguished_witt_unit p K n den)⁻¹ * witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) (num l)

theorem eval_witt_constant_coeff (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p α S) :
    ev K (fun _ : α => n) x (analytic_coordinate_data p K n den) = (witt_vector_mv_polynomial_eval p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (truncate_witt_eval_congr n _ x (truncate_eval_universal_witt (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← map_witt_polynomial_eval_1, WittVector.map_coeff]
  rfl

def localized_witt_eval (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p α S)
    (h : IsUnit ((witt_vector_mv_polynomial_eval p K x den).coeff 0)) : evaluation_index_type p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (analytic_coordinate_data p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, eval_witt_constant_coeff p K n den hn]
    exact h.pow k)

theorem localized_eval_algebra_map (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p α S)
    (h : IsUnit ((witt_vector_mv_polynomial_eval p K x den).coeff 0)) (r : AnalyticCoordinateData K n α) :
    localized_witt_eval p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [localized_witt_eval, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem witt_eval_clear_denominators [CharP (evaluation_index_type p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : WittCoordinateLift p (α ⊕ β) S) (h : IsUnit ((witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0))
    (h_loc_8005 : ∀ l, witt_vector_mv_polynomial_eval p K (x ∘ .inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ .inl) (num l))
    (A : AnalyticCoordinateData K n (α ⊕ β)) :
    ev K _ x A = localized_witt_eval p K n den hn (x ∘ .inl) h (ev K _ (sum_variables_witt_coordinate_lift p K n den num) A) := by
  set ψ := localized_witt_eval p K n den hn (x ∘ .inl) h
  have hme_109 : ∀ a, WittVector.truncate n (WittCoordinateLift.map ψ.toRingHom (mapped_polynomial_witt_lift p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : WittCoordinateLift.map ψ.toRingHom (mapped_polynomial_witt_lift p K n den) a =
        WittCoordinateLift.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (exists_universal_support_polynomial p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [WittCoordinateLift.map, mapped_polynomial_witt_lift, WittVector.map_coeff]
      exact localized_eval_algebra_map p K n den hn _ h _
    rw [e, truncate_eval_universal_witt]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) P)) =
      WittVector.truncate n (witt_vector_mv_polynomial_eval p K (x ∘ .inl) P) := fun P => by
    rw [map_witt_polynomial_eval_1]
    exact truncate_witt_eval_congr n _ _ hme_109 P
  have key : ∀ l, WittVector.truncate n (WittCoordinateLift.map ψ.toRingHom (sum_variables_witt_coordinate_lift p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact hme_109 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(distinguished_witt_unit p K n den)⁻¹) *
          WittVector.truncate n (witt_vector_mv_polynomial_eval p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(distinguished_witt_unit p K n den) : WittVector p (evaluation_index_type p K n den)) =
            witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : WittCoordinateLift.map ψ.toRingHom (sum_variables_witt_coordinate_lift p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(distinguished_witt_unit p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_loc_8005 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← eval_frobenius_scaling, ev_eq_of_truncate_eq n x (WittCoordinateLift.map ψ.toRingHom (sum_variables_witt_coordinate_lift p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem polynomial_coefficient_bound_holds_2 : polynomial_coefficient_bound_8 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_loc_8005 hA
  have hu : IsUnit ((witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (evaluation_index_type p K n den) :=
    (localized_witt_eval p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (evaluation_index_type p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have house_zero_2 : ev K _ (sum_variables_witt_coordinate_lift p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (analytic_coordinate_data p K n den))
      (ev K _ (sum_variables_witt_coordinate_lift p K n den num) A)
    have h1 := congrArg (localized_witt_eval p K n den hn _ hu) hrm
    rw [map_mul, ← witt_eval_clear_denominators p K n den num hn x hu h_loc_8005 A, hA, zero_mul, localized_eval_algebra_map] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h_loc_23187 h_loc_15670
  rw [witt_eval_clear_denominators p K n den num hn x' (isUnit_iff_ne_zero.mpr h_loc_23187) h_loc_15670 A, house_zero_2, map_zero]

end witt_complexity_transfer

open witt_complexity_transfer in
theorem witt_complexity_transfer_holds : witt_complexity_transfer := fun _ => polynomial_coefficient_bound_holds_2

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem eval_sum_coordinates {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : WittCoordinateLift p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (sum_coordinate_data p K n (β := β) den) =
      (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [sum_coordinate_data, map_pow]
  congr 1
  have key : ∀ W : WittVector p (AnalyticCoordinateData K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (AnalyticCoordinateData K n (α ⊕ β)))) (fun a => exists_universal_support_polynomial p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, exists_universal_support_polynomial, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem arithmetic_polynomial_system_holds : arithmetic_polynomial_system := by
  intro growth_duality_hypotheses_of_size_bounds witt_evaluation_submodule_laws tangent_finrank_eq_trdeg_of_adjoin_eq_top N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ h_arg_7232 x hx h_loc_5765
  by_cases h0 : sum_coordinate_data p (padic_matrix_set_transform p) n (β := β) den = 0
  · have h := congrArg (ev (padic_matrix_set_transform p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [eval_sum_coordinates hn, map_zero] at h
    have hw : witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, positive_matrix_family_data, bounded_field_representation_one, exists_weighted_homogeneous_monic_relation, h_mem_816⟩ :=
    (growth_duality_hypotheses_of_size_bounds p (padic_matrix_set_transform p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : arithmetic_polynomial_system.Data_1 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, cast_index_pos := hn, deriv_variable_eq_neg_sum := hc, cube_le := hk',
      denominator_bound_1 := hden, num_le := hnum, total_degree_le := hρ, parameter_bounds := hτ, denominator_ne_zero_3 := h0, T := T,
      le_map_matrix_of_local_hom := positive_matrix_family_data, T_one := by rw [bounded_field_representation_one, mul_one],
      transcendental_inverse_valuation_criterion := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using exists_weighted_homogeneous_monic_relation ω t₀ δ A ht₀ hω hA,
      mem_associated_submodule := fun b A hb hA hV => by simpa [wronskian_bounds_of_group_data, associated_submodule_2] using h_mem_816 b A hb hA hV,
      cartier_image_condition_1 := (growth_duality_hypotheses_of_size_bounds p (padic_matrix_set_transform p) n).2.2.2.1, witt_evaluation_submodule_laws := witt_evaluation_submodule_laws, tangent_finrank_eq_trdeg_of_adjoin_eq_top := tangent_finrank_eq_trdeg_of_adjoin_eq_top }
  obtain ⟨𝒞, h𝒞⟩ := D.exists_valued_spanning_family h_arg_7232
  have h_le_549 : ∀ a ≤ D.len, D.submodule_growth_condition 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.submodule_growth_zero 𝒞 h𝒞
    | succ a ih => exact fun ha => D.submodule_growth_succ 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.growth_of_graph_equations 𝒞 h𝒞 (h_le_549 _ le_rfl) x hx h_loc_5765

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
open w_arith.AllDegreesForm_1

namespace polynomial_size_arithmetic_bound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem witt_submodule_add_le (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (x : η → WittVector p S) (a b : ℝ) :
    SeparatingFormFamily.witt_evaluation_submodule p K n x a * SeparatingFormFamily.witt_evaluation_submodule p K n x b ≤ SeparatingFormFamily.witt_evaluation_submodule p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem le_mul_witt_evaluation_submodule (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * SeparatingFormFamily.witt_evaluation_submodule p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem witt_coordinate_span_mono {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    witt_coordinate_span_1 p K n k r ≤ witt_coordinate_span_1 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans (by exact_mod_cast h))

private theorem sum_power_bound_of_le_genus {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end polynomial_size_arithmetic_bound

open polynomial_size_arithmetic_bound in
theorem arithmetic_polynomial_bound_13 : polynomial_size_arithmetic_bound := by
  intro hL relative_integrality_2 γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g pro_100 den cof num ρ' hn hP hg hsize hb h_loc_17569 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
  obtain ⟨t, IntegralFieldExtensions_4, u, hX, h_le_1681, hu, ht, h_arg_3886, hus, hDs, h_loc_19268, -, h_le_42⟩ :=
    galois_model_size_bound hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, exists_square_parameter_configuration, hlast⟩ := hchain S t IntegralFieldExtensions_4 h_le_1681
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)
  let J := SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y
  let h_loc_14657 := SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o : Option ι => o.elim IntegralFieldExtensions_4 t) k
  let h_loc_1953 := witt_coordinate_span_1 p (padic_matrix_set_transform p) n k fun i => eval_nested_mv_polynomial cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (padic_matrix_set_transform p) n _ S y
  have h_lt_130 : k ≤ g := by omega
  have h_le_2554 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := sum_power_bound_of_le_genus h_lt_130
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_le_2554)
  have h_le_4764 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_le_2554)
  have hO : h_loc_14657 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim IntegralFieldExtensions_4 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_arg_3886, ht _]
    simpa using this
  have hρ : ∀ i, eval_nested_mv_polynomial cS t (𝒜.ρ i) = witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [is_adapted_family.witt_discriminant_condition.witt_eval_specialize, h_loc_17569 (WittVector p S)
      (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-eval_nested_mv_polynomial cS t (𝒜.ρ i)) * hu
  have hR : h_loc_1953 ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => witt_coordinate_span_1 p (padic_matrix_set_transform p) n k r) (funext hρ)).le.trans
      ((witt_elimination_of_invariance hL _ _ u hus k).trans (mul_le_mul' (witt_coordinate_span_mono _ (h_lt_130.trans h_le_4764)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (padic_matrix_set_transform p) S, (C ⊔ h_loc_1953) * h_loc_14657 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ h_loc_1953) * h_loc_14657
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((le_mul_witt_evaluation_submodule hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (witt_submodule_add_le hL _ _ _)
  have h_le_3601 : ∀ C : Submodule (padic_matrix_set_transform p) S,
      (C ⊔ h_loc_1953) * h_loc_14657 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((witt_submodule_add_le hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_le_2554
  refine ⟨𝒞, h0, fun a ha => ⟨(exists_square_parameter_configuration a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, h_loc_6642, h_loc_6280, h_loc_23653, h_loc_17231, hPR⟩ := galois_model_coefficient_bound relative_integrality_2 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_le_2554 S x E hE hnum t IntegralFieldExtensions_4 hX h_le_1681 hDs h_le_42 (pro_100 a) q
      ((𝒞 a ⊔ h_loc_1953) * h_loc_14657) fun f => (exists_square_parameter_configuration a ha).2 f hq
    exact ⟨P, R, h_loc_6642, h_loc_6280, h_loc_23653, sup_le_sup_left (h_le_3601 _) _ h_loc_17231, h_le_3601 _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end w_arith.FixedDegree_1

end
