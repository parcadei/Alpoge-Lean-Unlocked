module
public import P.BoundedIntegralPolynomialData_M76093

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def binary_relation_term (l : ι) : RelationTerm (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem distinguished_index_fst (l : ι) : (binary_relation_term l).1 = (l, 0) := rfl

private theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => 2) K 1 γ ≤ weight_filtration_1 p _ K 1 γ' := fun _ hQ =>
  (mem_iff_support_weight_le (p := p)).2 fun a ha => ((mem_iff_support_weight_le (p := p)).1 hQ a ha).trans h

private theorem mul_mem_weight_filtration_mono {S : Set (AnalyticCoordinateData K 2 ι)} {Q A : AnalyticCoordinateData K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ weight_filtration_1 p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * weight_filtration_1 p _ K 1 b) :
    Q * A ∈ Submodule.span K S * weight_filtration_1 p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem polynomial_filtration_mono_1 {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    bounded_coordinate_submodule p K ρ b ≤ bounded_coordinate_submodule p K ρ b' :=
  mul_le_mul' le_rfl (mem_weight_filtration_mono_2 (by exact_mod_cast h))

private theorem witt_lift_constant_coeff {S : Type} [CommRing S] [Algebra K S]
    (χ : AnalyticCoordinateData K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((aeval_witt_coordinates p K f).coeff 0) = aeval (fun l => χ (X (binary_relation_term l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (exists_universal_support_polynomial p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [exists_universal_support_polynomial, binary_relation_term]

private theorem witt_lift_mul_coeff_zero (f f' : MvPolynomial ι ℤ) :
    (aeval_witt_coordinates p K (f * f')).coeff 0 =
      (aeval_witt_coordinates p K f).coeff 0 * (aeval_witt_coordinates p K f').coeff 0 := by
  have h := witt_lift_constant_coeff (p := p) (AlgHom.id K (AnalyticCoordinateData K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem ev_eq_zero_of_mem_section (hComp : polynomial_section_condition) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : WittCoordinateLift p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : AnalyticCoordinateData K 2 ι} (hA : A ∈ bounded_coordinate_submodule p K ρ b) : ev K _ x A = 0 := by
  rw [bounded_coordinate_submodule] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem witt_lift_coeff_zero_mem (hComp : polynomial_section_condition) [CharP K p] (f : MvPolynomial ι ℤ) :
    (aeval_witt_coordinates p K f).coeff 0 ∈ weight_filtration_1 p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem witt_lift_coeff_one_mem (hComp : polynomial_section_condition) [CharP K p] (f : MvPolynomial ι ℤ) :
    padic_polynomial_hom p K f ∈ weight_filtration_1 p _ K 1 f.totalDegree := by
  have h := pow_mem_weight_filtration_4 (witt_lift_coeff_zero_mem hComp (K := K) f) p
  rw [padic_polynomial_hom]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (ξ : RelationTerm (fun _ : ι => 2) → K)

private def parameter_evaluation : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (binary_relation_term t.1)).toRingHom

private def relation_polynomial_1 (v : RelationTerm (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (parameter_evaluation 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def binary_coordinate_ideal : Ideal (AnalyticCoordinateData K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (relation_polynomial_1 𝒟 ξ v))

private def partial_specialization : AnalyticCoordinateData K 2 ι →ₐ[K] AnalyticCoordinateData K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem partial_specialization_apply_var (v : RelationTerm (fun _ : ι => 2)) :
    partial_specialization 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem quotient_partial_specialization (f : AnalyticCoordinateData K 2 ι) :
    Ideal.Quotient.mk (binary_coordinate_ideal 𝒟 ξ) (partial_specialization 𝒟 ξ f) = Ideal.Quotient.mk (binary_coordinate_ideal 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (binary_coordinate_ideal 𝒟 ξ)).comp (partial_specialization 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (binary_coordinate_ideal 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases wed_100 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [partial_specialization_apply_var, wed_100]
    · simp only [AlgHom.comp_apply, partial_specialization_apply_var, wed_100, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [relation_polynomial_1, wed_100]
  exact AlgHom.congr_fun h f

private theorem eval_partial_specialization_1 (f : AnalyticCoordinateData K 2 ι) : eval ξ (partial_specialization 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (partial_specialization 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases wed_100 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [partial_specialization_apply_var, wed_100]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem constant_coeff_eq_aeval_map (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    partial_specialization 𝒟 ξ ((aeval_witt_coordinates p K (eval_nested_polynomial (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (binary_relation_term l.1)) (q.map (parameter_evaluation 𝒟 ξ)) := by
  rw [witt_lift_constant_coeff, eval_nested_polynomial, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [partial_specialization_apply_var, parameter_evaluation, distinguished_index_fst]
  · simp [partial_specialization_apply_var, distinguished_index_fst, l.2]

private theorem specialize_complement_eq_map (l : {l // l ∉ 𝒟.T}) :
    relation_polynomial_1 𝒟 ξ (binary_relation_term l.1) = (𝒟.ν l).map (parameter_evaluation 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem factor_eq_x_sub_c {v : RelationTerm (fun _ : ι => 2)} (wed_100 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    relation_polynomial_1 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right wed_100

private theorem partial_specialization_eq_prod_deriv [Fintype ι] :
    partial_specialization 𝒟 ξ ((aeval_witt_coordinates p K 𝒟.exists_section_derivative_matrix).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (relation_polynomial_1 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : partial_specialization 𝒟 ξ ((aeval_witt_coordinates p K
      (eval_nested_polynomial (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (binary_relation_term l.1))
        (Polynomial.derivative (relation_polynomial_1 𝒟 ξ (binary_relation_term l.1))) := by
    rw [constant_coeff_eq_aeval_map, specialize_complement_eq_map, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => binary_relation_term l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [witt_lift_constant_coeff, PolynomialEliminationData.exists_section_derivative_matrix, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (witt_lift_constant_coeff _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (relation_polynomial_1 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ wed_100 => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine wed_100 (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [factor_eq_x_sub_c 𝒟 ξ hv']

private def witt_relation_coordinate (y : RelationTerm (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem auxiliary_polynomial_specialization_bound (hRoot : homogenization_condition_1) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, parameter_evaluation 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : RelationTerm (fun _ : ι => 2) → K)
    (hy : ∀ v, (relation_polynomial_1 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (relation_polynomial_1 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : WittCoordinateLift p ι K, ideal_point_condition (Set.range 𝒟.rel) x ∧
      ∀ v : RelationTerm (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have h_loc_8166 (v : RelationTerm (fun _ : ι => 2)) (wed_100 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [factor_eq_x_sub_c 𝒟 ξ wed_100, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => witt_relation_coordinate y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = parameter_evaluation 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := h_loc_8166 (binary_relation_term t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, parameter_evaluation, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (parameter_evaluation 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have scaled_root_bound (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (binary_relation_term l.1) := by
    have wed_100 := hy (binary_relation_term l.1)
    rw [specialize_complement_eq_map] at wed_100
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact wed_100.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact wed_100.2
  choose Y hY h_mem_1528 using scaled_root_bound
  let x : WittCoordinateLift p ι K := fun l => if h : l ∈ 𝒟.T then witt_relation_coordinate y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [PolynomialEliminationData.rel, eval_nested_polynomial, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ wed_100
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, witt_relation_coordinate, hj']
    · obtain rfl : j = 0 := wed_100.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact h_mem_1528 ⟨l, hl⟩

end Local

private theorem degree_of_aeval_le {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sized_mono [Fintype ι] [DecidableEq ι] {𝒟 : PolynomialEliminationData ι} {g g' : ℕ} (h : g ≤ g')
    (h_loc_11149 : 𝒟.Sized_1 g) : 𝒟.Sized_1 g' where
  card_le := h_loc_11149.card_le.trans h
  bounded l := ⟨(h_loc_11149.bounded l).1.trans h, fun k => effective_form_bound_mono h ((h_loc_11149.bounded l).2 k)⟩
  pos := h_loc_11149.pos
  bounded_family := effective_form_bound_mono h h_loc_11149.bounded_family
  section_derivative_dvd := h_loc_11149.section_derivative_dvd
  lead_dvd_error := h_loc_11149.lead_dvd_error

private theorem degree_cost_le_iterate {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, h_loc_15676⟩, exists_strip_exp_power⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_loc_15676 b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have hlo_110 : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (h_loc_15676 _)
  have h_loc_21002 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := h_loc_21002.trans (exists_strip_exp_power g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem section_derivative_divisibility (hComp : polynomial_section_condition) (hRoot : homogenization_condition_1)
    (h_loc_22093 : polynomial_evaluation_condition_9) (h_loc_6057 : polynomial_specialization_condition_2) [Fintype ι] [DecidableEq ι] {𝒟 : PolynomialEliminationData ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (h_loc_2086 : 𝒟.exists_section_derivative_matrix ∣ 𝒟.E)
    {A' r c : AnalyticCoordinateData K 2 ι}
    {N : Submodule K (AnalyticCoordinateData K 2 ι)}
    (bounded_field_representation_one : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (h_mem_816 : ∀ x : WittCoordinateLift p ι K, witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (exists_weighted_homogeneous_monic_relation : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (padic_polynomial_hom p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0) * N) :
    (aeval_witt_coordinates p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((aeval_witt_coordinates p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : parameter_evaluation 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have h_loc_11991 : aeval (R := K) ξ ((aeval_witt_coordinates p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [witt_lift_constant_coeff, PolynomialEliminationData.lead, map_prod] at h_loc_11991
    have h' := Finset.prod_ne_zero_iff.1 h_loc_11991 l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [parameter_evaluation, aeval_X]
    rfl
  set I := binary_coordinate_ideal 𝒟 ξ
  have eva_108 (v : RelationTerm (fun _ : ι => 2)) : relation_polynomial_1 𝒟 ξ v ≠ 0 := by
    by_cases wed_100 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = binary_relation_term l.1 :=
        ⟨⟨v.1.1, wed_100.1⟩, Subtype.ext (Prod.ext rfl wed_100.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [specialize_complement_eq_map, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [factor_eq_x_sub_c 𝒟 ξ wed_100]
      exact Polynomial.X_sub_C_ne_zero _
  have h_mem_2153 (y : RelationTerm (fun _ : ι => 2) → K)
      (hy : ∀ v, (relation_polynomial_1 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (relation_polynomial_1 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (padic_polynomial_hom p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := auxiliary_polynomial_specialization_bound 𝒟 ξ hRoot hlead y hy
    have hE : eval y (padic_polynomial_hom p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, padic_polynomial_hom, map_pow]
      congr 1
      have h₁ := witt_lift_constant_coeff (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := witt_lift_constant_coeff (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} wed_100 hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := bounded_field_representation_one l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 wed_100
      omega
    rw [map_mul, hE, hA]
    by_cases h_loc_1940 : (aeval x 𝒟.E).coeff 0 = 0
    · rw [h_loc_1940, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [h_mem_816 x ⟨hx0, h_loc_1940⟩, mul_zero]
  have hSR := h_loc_22093 K _ (relation_polynomial_1 𝒟 ξ) (padic_polynomial_hom p K 𝒟.E * A') eva_108 h_mem_2153
  have blo_104 : Ideal.Quotient.mk I ((aeval_witt_coordinates p K 𝒟.exists_section_derivative_matrix).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (padic_polynomial_hom p K 𝒟.E * A') = 0 := by
    rw [← quotient_partial_specialization, partial_specialization_eq_prod_deriv, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := h_loc_2086
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : padic_polynomial_hom p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (aeval_witt_coordinates p K 𝒟.exists_section_derivative_matrix).coeff 0
    set b := (aeval_witt_coordinates p K d).coeff 0
    have h_loc_16210 : padic_polynomial_hom p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [padic_polynomial_hom, hd, witt_lift_mul_coeff_zero, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, h_loc_16210, h, map_mul, map_mul, map_pow, ← h_loc_16210, blo_104, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← quotient_partial_specialization, Ideal.Quotient.eq_zero_iff_mem]
    have h := constant_coeff_eq_aeval_map (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← specialize_complement_eq_map] at h
    change partial_specialization 𝒟 ξ ((aeval_witt_coordinates p K (eval_nested_polynomial _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have hlo_136 : Submodule.span K (Set.range fun l => (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have h_loc_1499 : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (hlo_136 hr)
    rwa [sub_sub_cancel] at h
  have hfr : partial_specialization 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, quotient_partial_specialization, Ideal.Quotient.eq_zero_iff_mem]
    exact h_loc_1499
  have h_loc_10644 (v : RelationTerm (fun _ : ι => 2)) :
      (partial_specialization 𝒟 ξ r).degreeOf v < (relation_polynomial_1 𝒟 ξ v).natDegree := by
    have hle := degree_of_aeval_le (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases wed_100 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left wed_100, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = binary_relation_term l.1 :=
          ⟨⟨v.1.1, wed_100.1⟩, Subtype.ext (Prod.ext rfl wed_100.2)⟩
        rw [specialize_complement_eq_map, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (exists_weighted_homogeneous_monic_relation l)
      · rw [ite_eq_right wed_100, zero_mul] at hle
        rw [factor_eq_x_sub_c 𝒟 ξ wed_100, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have house_zero_2 := h_loc_6057 K _ (relation_polynomial_1 𝒟 ξ) (partial_specialization 𝒟 ξ r) hfr h_loc_10644
  rw [← eval_partial_specialization_1 𝒟 ξ r, house_zero_2, map_zero, mul_zero]

theorem multivariate_polynomial_property_22 : mv_polynomial_condition_2 := by
  intro hComp hRoot h_loc_22093 h_loc_6057 G G' h_le_8207 h_arg_7605 h_ne_79 h_loc_22327 ι _ _ 𝒟 g hg
  obtain ⟨hsize, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := degree_cost_le_iterate h_le_8207 g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, parabolic_lie_automorphism_exp_of_nilpotent_ad, fun p _ K _ _ _ A hA h_mem_816 => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases h_loc_1940 : 𝒟.E = 0
  · have h : padic_polynomial_hom p K 𝒟.E = 0 := by simp [h_loc_1940, padic_polynomial_hom, aeval_witt_coordinates, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, h_arg_3358⟩ := h_arg_7605 ι 𝒟 g hg
  obtain ⟨A', h_arg_5353, h_arg_2135, hA'⟩ := h_ne_79 ι 𝒟 g hg p K A hA
  have height_ratio_le (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (aeval_witt_coordinates p K f).coeff 0 ∈ weight_filtration_1 p _ K 1 b :=
    mem_weight_filtration_mono_2 ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (witt_lift_coeff_zero_mem hComp f)
  have h_loc_16210 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      padic_polynomial_hom p K f ∈ weight_filtration_1 p _ K 1 b :=
    mem_weight_filtration_mono_2 (by exact_mod_cast hf) (witt_lift_coeff_one_mem hComp f)
  have hE := h_loc_16210 𝒟.E hg.bounded_family.1
  have hB : padic_polynomial_hom p K 𝒟.E ^ 3 * A' ∈ weight_filtration_1 p _ K 1 g₁ :=
    mem_weight_filtration_mono_2 (le_of_eq (by push_cast [g₁]; ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hE 3) h_arg_5353)
  obtain ⟨r, h_le_4856, hr⟩ := h_loc_22327 ι 𝒟 g₁ (sized_mono (by omega) hg) p K _ hB
  have h_loc_22756 (x : WittCoordinateLift p ι K) (hx : witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := ev_eq_zero_of_mem_section hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, h_mem_816 x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have hlo_102 := section_derivative_divisibility hComp hRoot h_loc_22093 h_loc_6057 hg.pos hg.section_derivative_dvd h_arg_2135
    h_loc_22756 h_le_4856 hr
  have h_lt_325 := height_ratio_le 𝒟.lead h_arg_3358.1
  have h_ne_zero_1086 := h_loc_16210 𝒟.lead h_arg_3358.1
  have h₁ : (aeval_witt_coordinates p K 𝒟.lead).coeff 0 * (padic_polynomial_hom p K 𝒟.lead ^ g₁ *
      (padic_polynomial_hom p K 𝒟.E ^ 3 * A')) ∈ bounded_coordinate_submodule p K 𝒟.rel (G g₁ + G g) := by
    have h := mul_mem_weight_filtration_mono (b' := ((G g₁ + G g : ℕ) : ℝ)) h_lt_325 (by push_cast; rfl) hr
    rw [mul_sub, hlo_102, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (aeval_witt_coordinates p K 𝒟.lead).coeff 0 * padic_polynomial_hom p K 𝒟.lead ^ g₁ * padic_polynomial_hom p K 𝒟.E ^ 3 ∈
      weight_filtration_1 p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    mem_weight_filtration_mono_2 (le_of_eq (by push_cast; ring)) (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 h_lt_325 (pow_mem_weight_filtration_4 h_ne_zero_1086 g₁)) (pow_mem_weight_filtration_4 hE 3))
  have h₂ := mul_mem_weight_filtration_mono (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (aeval_witt_coordinates p K 𝒟.lead).coeff 0 * padic_polynomial_hom p K 𝒟.lead ^ g₁ * padic_polynomial_hom p K 𝒟.E ^ 3 *
      padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ g * A ∈ bounded_coordinate_submodule p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (polynomial_filtration_mono_1 (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (polynomial_filtration_mono_1 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.lead_dvd_error
  obtain ⟨c₂, hc₂⟩ := hg.section_derivative_dvd
  have exists_weighted_homogeneous_monic_relation (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ h_loc_1940))
      (right_ne_zero_of_mul (h ▸ h_loc_1940))
    rw [← h] at h'
    have := hg.bounded_family.1
    omega
  have ten_101 : (aeval_witt_coordinates p K 𝒟.E).coeff 0 ^ (p - 1) ∈ weight_filtration_1 p _ K 1 g := by
    refine mem_weight_filtration_mono_2 ?_ (pow_mem_weight_filtration_4 (witt_lift_coeff_zero_mem hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.bounded_family.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (aeval_witt_coordinates p K c₁).coeff 0 * (aeval_witt_coordinates p K 𝒟.E).coeff 0 ^ (p - 1) *
      padic_polynomial_hom p K c₁ ^ g₁ * padic_polynomial_hom p K c₂ ^ g ∈ weight_filtration_1 p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    mem_weight_filtration_mono_2 (le_of_eq (by push_cast; ring)) (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2
      (height_ratio_le c₁ (exists_weighted_homogeneous_monic_relation _ _ hc₁)) ten_101) (pow_mem_weight_filtration_4 (h_loc_16210 c₁ (exists_weighted_homogeneous_monic_relation _ _ hc₁)) g₁))
      (pow_mem_weight_filtration_4 (h_loc_16210 c₂ (exists_weighted_homogeneous_monic_relation _ _ hc₂)) g))
  have h_loc_9427 : padic_polynomial_hom p K 𝒟.E = (aeval_witt_coordinates p K 𝒟.lead).coeff 0 *
      ((aeval_witt_coordinates p K c₁).coeff 0 * (aeval_witt_coordinates p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← witt_lift_mul_coeff_zero, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, padic_polynomial_hom]
  have h_loc_11752 : padic_polynomial_hom p K 𝒟.E = padic_polynomial_hom p K 𝒟.lead * padic_polynomial_hom p K c₁ := by
    simp only [padic_polynomial_hom]
    rw [hc₁, witt_lift_mul_coeff_zero, mul_pow]
  have h_loc_13482 : padic_polynomial_hom p K 𝒟.E = padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix * padic_polynomial_hom p K c₂ := by
    simp only [padic_polynomial_hom]
    rw [hc₂, witt_lift_mul_coeff_zero, mul_pow]
  have hsplit : padic_polynomial_hom p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((aeval_witt_coordinates p K c₁).coeff 0 * (aeval_witt_coordinates p K 𝒟.E).coeff 0 ^ (p - 1) *
        padic_polynomial_hom p K c₁ ^ g₁ * padic_polynomial_hom p K c₂ ^ g) *
      ((aeval_witt_coordinates p K 𝒟.lead).coeff 0 * padic_polynomial_hom p K 𝒟.lead ^ g₁ * padic_polynomial_hom p K 𝒟.E ^ 3 *
        padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ g * A) := by
    calc padic_polynomial_hom p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((aeval_witt_coordinates p K 𝒟.lead).coeff 0 *
          ((aeval_witt_coordinates p K c₁).coeff 0 * (aeval_witt_coordinates p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (padic_polynomial_hom p K 𝒟.lead * padic_polynomial_hom p K c₁) ^ g₁ * padic_polynomial_hom p K 𝒟.E ^ 3 *
          (padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix * padic_polynomial_hom p K c₂) ^ g * A := by
          rw [← h_loc_9427, ← h_loc_11752, ← h_loc_13482]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact polynomial_filtration_mono_1 𝒟.rel hsize (mul_mem_weight_filtration_mono hQ (by push_cast; rfl) h₃)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
