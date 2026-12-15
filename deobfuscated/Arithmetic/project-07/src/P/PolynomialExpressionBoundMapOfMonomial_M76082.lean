import P.CutOutInWeight_M60960

noncomputable section
namespace w_arith.Deduction_1.AnySector_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1 w_arith.Deduction_1.SectorPacking_1

namespace PolynomialRelations_10

def polynomial_expression_bound_map_of_monomials {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem eval_linear_substitution_first {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (polynomial_expression_bound_map_of_monomials a b c d 0) = a * x 0 + b * x 1 := by
  simp [polynomial_expression_bound_map_of_monomials]

@[simp] theorem eval_linear_substitution_second {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (polynomial_expression_bound_map_of_monomials a b c d 1) = c * x 0 + d * x 1 := by
  simp [polynomial_expression_bound_map_of_monomials]

theorem aeval_ternary_specialization {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem linear_substitution_comp_of_inverse {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (polynomial_expression_bound_map_of_monomials a' b' c' d')).comp (aeval (polynomial_expression_bound_map_of_monomials a b c d)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, aeval_ternary_specialization, eval_linear_substitution_first,
      eval_linear_substitution_second, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem total_degree_const_mul_var_le_one {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem linear_fraction_total_degree_le_one_1 {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (polynomial_expression_bound_map_of_monomials a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (total_degree_const_mul_var_le_one _ _) (total_degree_const_mul_var_le_one _ _))

theorem total_degree_aeval_le_of_weighted_homogeneous {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem determinant_sq_eq_one (p : FinitePadicDifferentialData) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem det_mul_self_eq_one {R : Type*} [CommRing R] (p : FinitePadicDifferentialData) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (determinant_sq_eq_one p)
  push_cast at h
  exact h

def padic_weight_transform (p : FinitePadicDifferentialData) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem weight_transform_linear_identity (p : FinitePadicDifferentialData) (w : ℤ × ℤ) :
    p.a * (padic_weight_transform p w).1 + p.b * (padic_weight_transform p w).2 = w.1 ∧ p.c * (padic_weight_transform p w).1 + p.d * (padic_weight_transform p w).2 = w.2 :=
  ⟨by simp only [padic_weight_transform]; linear_combination w.1 * determinant_sq_eq_one p,
    by simp only [padic_weight_transform]; linear_combination w.2 * determinant_sq_eq_one p⟩

theorem padic_weight_transform_injective (p : FinitePadicDifferentialData) : Function.Injective (padic_weight_transform p) := fun w w' h => by
  have h1 := weight_transform_linear_identity p w
  have h2 := weight_transform_linear_identity p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem padic_weight_transform_mem {p : FinitePadicDifferentialData} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ rational_pair_locus p.α) :
    (((padic_weight_transform p w).1 : ℚ), ((padic_weight_transform p w).2 : ℚ)) ∈ p.set := by
  have h := weight_transform_linear_identity p w
  have e1 : (p.a : ℚ) * ((padic_weight_transform p w).1 : ℚ) + p.b * ((padic_weight_transform p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((padic_weight_transform p w).1 : ℚ) + p.d * ((padic_weight_transform p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ rational_pair_locus p.α
  rw [e1, e2]
  exact hw

def coordinate_polynomials (p : FinitePadicDifferentialData) : Fin 2 → BinaryPolynomial_1 := polynomial_expression_bound_map_of_monomials (p.a : ℚ) p.b p.c p.d

def padic_substitution_forms (p : FinitePadicDifferentialData) : Fin 2 → BinaryPolynomial_1 :=
  polynomial_expression_bound_map_of_monomials (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem aeval_comp_inverse_eq_id (p : FinitePadicDifferentialData) : (aeval (padic_substitution_forms p)).comp (aeval (coordinate_polynomials p)) = AlgHom.id ℚ BinaryPolynomial_1 :=
  linear_substitution_comp_of_inverse _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * det_mul_self_eq_one (R := ℚ) p,
      by linear_combination y * det_mul_self_eq_one (R := ℚ) p⟩

theorem coordinate_substitution_comp_inverse (p : FinitePadicDifferentialData) : (aeval (coordinate_polynomials p)).comp (aeval (padic_substitution_forms p)) = AlgHom.id ℚ BinaryPolynomial_1 :=
  linear_substitution_comp_of_inverse _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * det_mul_self_eq_one (R := ℚ) p,
      by linear_combination y * det_mul_self_eq_one (R := ℚ) p⟩

def subst (p : FinitePadicDifferentialData) : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 :=
  AlgEquiv.ofAlgHom (aeval (padic_substitution_forms p)) (aeval (coordinate_polynomials p)) (aeval_comp_inverse_eq_id p) (coordinate_substitution_comp_inverse p)

theorem padic_substitution_action (p : FinitePadicDifferentialData) (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [energy_gap_le_perturbed_norm_sq, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, padic_substitution_forms, eval_linear_substitution_first, eval_linear_substitution_second]
  simp

theorem subst_point_int_cast (p : FinitePadicDifferentialData) (w : ℤ × ℤ) :
    energy_gap_le_perturbed_norm_sq (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((padic_weight_transform p w).1 : ℚ), ((padic_weight_transform p w).2 : ℚ)) := by
  rw [padic_substitution_action]
  refine Prod.ext ?_ ?_ <;> simp only [padic_weight_transform] <;> push_cast <;> ring

theorem total_degree_subst (p : FinitePadicDifferentialData) (f : BinaryPolynomial_1) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (total_degree_aeval_le_of_weighted_homogeneous _ (linear_fraction_total_degree_le_one_1 _ _ _ _) f) ?_
  have h : aeval (coordinate_polynomials p) (subst p f) = f := AlgHom.congr_fun (coordinate_substitution_comp_inverse p) f
  calc f.totalDegree = (aeval (coordinate_polynomials p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := total_degree_aeval_le_of_weighted_homogeneous _ (linear_fraction_total_degree_le_one_1                     _ _ _ _) _

theorem subst_point_zero (p : FinitePadicDifferentialData) : energy_gap_le_perturbed_norm_sq (subst p) 0 = 0 := by
  rw [padic_substitution_action]
  simp

theorem exists_int_preimage_subst (p : FinitePadicDifferentialData) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, energy_gap_le_perturbed_norm_sq (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [padic_substitution_action]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * det_mul_self_eq_one (R := ℚ) p
  · linear_combination (z.2 : ℚ) * det_mul_self_eq_one (R := ℚ) p

theorem set_subset_subst_image (p : FinitePadicDifferentialData) : p.set ⊆ energy_gap_le_perturbed_norm_sq (subst p) '' rational_pair_locus p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [padic_substitution_action]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * det_mul_self_eq_one (R := ℚ) p
  · linear_combination z.2 * det_mul_self_eq_one (R := ℚ) p

theorem rational_pair_locus_mono {q α : ℝ} (hq : 0 < q) (h_loc_18864 : q ≤ α) : rational_pair_locus q ⊆ rational_pair_locus α := by
  rintro z ⟨h0, h1⟩
  have h_loc_23187 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right h_loc_18864 hx)⟩

theorem nonnegative_binary_polynomial_estimate (hR : binary_value_or_dyadic_derivation) (hC : polynomial_values_condition) {g : BinaryPolynomial_1} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α → 0 ≤ val g z) (hnt : ¬ complex_realization_condition g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (h_loc_18864 : (q : ℝ) ≤ α) : binary_value_condition_1 g (rational_pair_locus q) := by
  have hsub := rational_pair_locus_mono (by exact_mod_cast hq) h_loc_18864
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem rational_locus_value_criterion (hL : homogeneous_polynomial_values_condition) (hR : binary_value_or_dyadic_derivation) (hY : InvariantOrthogonalityConditions) (hC : polynomial_values_condition)
    {g : BinaryPolynomial_1} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α → 0 ≤ val g z) (hnt : ¬ complex_realization_condition g)
    (hd : 3 ≤ g.totalDegree) : binary_value_condition_1 g (rational_pair_locus α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans tangent_size_one_of_height_axioms
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right tangent_size_one_of_height_axioms hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (nonnegative_binary_polynomial_estimate hR hC hinj hnn hnt hd (by exact_mod_cast hq) rat_norm_inv_two_le_one.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h_loc_23187 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have spe_100 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact nonnegative_binary_polynomial_estimate hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem subset_value_criterion (hL : homogeneous_polynomial_values_condition) (h_loc_8922 : matrix_family_continuity_condition) (hR : binary_value_or_dyadic_derivation) (hY : InvariantOrthogonalityConditions)
    (hC : polynomial_values_condition) {f : BinaryPolynomial_1} {S : Set (ℚ × ℚ)} (hnt : ¬ complex_realization_condition f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : FinitePadicDifferentialData) (hp : p.set ⊆ S) : binary_value_condition_1 f p.set := by
  obtain ⟨exi_115, -, -, h_loc_5707, -, -, commuting_matrix_polynomial_relation⟩ := h_loc_8922 (subst p) f (rational_pair_locus p.α) (subst_point_zero p)
  have com_102 : ∀ w : ℤ × ℤ, val (subst p f) w = val f (padic_weight_transform p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [exi_115, subst_point_int_cast]
  refine (hL f).1 _ _ (set_subset_subst_image p) (commuting_matrix_polynomial_relation (exists_int_preimage_subst p)
    (rational_locus_value_criterion hL hR hY hC p.pos ?_ ?_ (fun h => hnt (h_loc_5707 h)) (by rw [total_degree_subst]; exact hd)))
  · intro w hw w' hw' h
    rw [com_102, com_102] at h
    exact padic_weight_transform_injective p (hinj (hp (padic_weight_transform_mem hw)) (hp (padic_weight_transform_mem hw')) h)
  · intro w hw
    rw [com_102]
    exact hnn _ (hp (padic_weight_transform_mem hw))

end PolynomialRelations_10

open PolynomialRelations_10 in
theorem polynomial_value_condition_is_true : polynomial_value_condition_8 := by
  intro hL h_loc_8922 hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, h_loc_14536⟩ := hS
  have hnt : ¬ complex_realization_condition f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List FinitePadicDifferentialData, (∀ p ∈ Q, p.set ⊆ S) → binary_value_condition_1 f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (subset_value_criterion hL h_loc_8922 hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (h_loc_14536 z).1 hz) (hU P fun p hp z hz => (h_loc_14536 z).2 ⟨p, hp, hz⟩)

end w_arith.Deduction_1.AnySector_1
