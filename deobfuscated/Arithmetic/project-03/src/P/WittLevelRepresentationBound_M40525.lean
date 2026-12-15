module
public import P.UniformWeightedNonvanishing_M24331
public import P.DifferentialGenericPoint_M19796
public import P.MemIffSupportWeightLe_M28137
public import P.DisjointAverageNormDistBounds_M58801
public import P.MapMulOfDerivEqZero_M13097
public import P.MemBinaryPadicWeightFiltrationOfLe_M78123

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith w_arith.AbelianHeights_1.TaylorExpansion

section boundedness_dedekind_hypothesis

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : JacobianSystem ι)

private def dependent_coordinate_transform (i : V.dependent) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) :=
  derivation_correction p (dependent_derivation p V i) (integer_polynomial_lift p V.Δ) ((V.witt_constraint_polynomials p i).coeff 0) F

private def transform_dependent_list (L : List V.dependent) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) :=
  L.foldr (dependent_coordinate_transform p V) F

private def degreeBound_1 : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (dependency_polynomial V li.1 li.2).totalDegree

private theorem equation_total_degree_le (i : V.dependent) : (V.eqn i).totalDegree ≤ degreeBound_1 V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold degreeBound_1
  omega

private theorem delta_total_degree_le : V.Δ.totalDegree ≤ degreeBound_1 V := by
  unfold degreeBound_1
  omega

private theorem dependent_polynomial_total_degree_le (l i : V.dependent) :
    (dependency_polynomial V l i).totalDegree ≤ degreeBound_1 V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (dependency_polynomial V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold degreeBound_1
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem mem_weight_filtration_mono_1 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ ≤ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem dependent_derivation_pow_prime (i : V.dependent) (s : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    dependent_derivation p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem dependent_derivation_mem_filtration {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω a →
      dependent_derivation p V i x ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω
        (a + (degreeBound_1 V : ℝ) / p)) ∧
    integer_polynomial_lift p V.Δ ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω ((degreeBound_1 V : ℝ) / p) ∧
    (V.witt_constraint_polynomials p i).coeff 0 ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω
      ((degreeBound_1 V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => dependent_transform_weight_bound p V hω i
    (fun l => dependent_polynomial_total_degree_le V l i) hx, ?_, ?_⟩
  · exact mem_weight_filtration_mono_1 p
      (div_le_div_of_nonneg_right (by exact_mod_cast delta_total_degree_le V) hp.le)
      (padic_transform_degree_bound p hω V.Δ)
  · rw [mapped_equation_eq]
    exact mem_weight_filtration_mono_1 p
      (div_le_div_of_nonneg_right (by exact_mod_cast equation_total_degree_le V i) hp.le)
      (padic_transform_degree_bound p hω (V.eqn i))

private theorem witt_level_representation_bound (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem dependent_transform_mem_filtration {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω d) :
    dependent_coordinate_transform p V i F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (d + 4 * degreeBound_1 V) := by
  obtain ⟨hE, hδ, hρ⟩ := dependent_derivation_mem_filtration p V hω i
  have hD : (0 : ℝ) ≤ (degreeBound_1 V : ℝ) / p := by positivity
  exact mem_weight_filtration_mono_1 p (witt_level_representation_bound p d _ (Nat.cast_nonneg _)).1
    (atlas_transform_complexity (p := p) (E := dependent_derivation p V i) (δ₀ := integer_polynomial_lift p V.Δ)
      (ρ := (V.witt_constraint_polynomials p i).coeff 0) (Mri_100 := fun γ => weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ)
      (fun _ _ _ _ hx hy => mul_mem_weight_filtration_add_2 hx hy) (fun _ _ h => mem_weight_filtration_mono_1 p h) hD hD hD hδ hρ hE hF)

private theorem transform_mem_weight_filtration_1 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω d) :
    transform_dependent_list p V L F ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (d + L.length * (4 * degreeBound_1 V)) := by
  induction L with
  | nil => simpa [transform_dependent_list] using hF
  | cons i L ih =>
    refine mem_weight_filtration_mono_1 p (le_of_eq ?_) (dependent_transform_mem_filtration p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem transform_dependent_list_add (L : List V.dependent) (F G : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    transform_dependent_list p V L (F + G) = transform_dependent_list p V L F + transform_dependent_list p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [transform_dependent_list, List.foldr_cons] at ih ⊢
    rw [ih]
    exact finset_transform_add _ _ _ _ _ _

private theorem transform_dependent_list_mul (L : List V.dependent) {s : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hs : ∀ i, dependent_derivation p V i s = 0) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    transform_dependent_list p V L (s * F) = s * transform_dependent_list p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [transform_dependent_list, List.foldr_cons] at ih ⊢
    rw [ih]
    exact map_mul_of_deriv_eq_zero _ _ _ _ (hs i) _

private theorem eval_transform_dependent_list (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) (transform_dependent_list p V L F) =
      (eval z V.Δ : PrimeLocalAnalysis.padic_matrix_set_transform p) ^ (2 * (p - 1) * L.length) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F := by
  induction L with
  | nil => simp [transform_dependent_list]
  | cons i L ih =>
    simp only [transform_dependent_list, List.foldr_cons] at ih ⊢
    rw [dependent_coordinate_transform, map_transform_of_vanishing p _ _ _ (Fact.out : p.Prime).pos, ih, eval_integer_polynomial_lift]
    · rw [List.length_cons]
      ring
    · rw [mapped_equation_eq, eval_integer_polynomial_lift, hz, Int.cast_zero]

private def dependent_list_weight_condition (L : List V.dependent) (d : ℝ) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
    (∀ i, A i ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 d ∧
      B i ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 d ∧
        C i ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.witt_constraint_polynomials p i).coeff 0 * A i +
      ((V.witt_constraint_polynomials p i).coeff 1 * B i + (V.witt_constraint_polynomials p i).coeff 0 ^ p * C i))

private theorem dependent_coordinate_transform_zero (i : V.dependent) : dependent_coordinate_transform p V i 0 = 0 := by
  unfold dependent_coordinate_transform
  simpa using map_mul_of_deriv_eq_zero p (dependent_derivation p V i) (integer_polynomial_lift p V.Δ)
    ((V.witt_constraint_polynomials p i).coeff 0) (s := 0) (map_zero _) 0

private theorem dependent_transform_degree_step (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} (h : dependent_list_weight_condition p V L d F) :
    dependent_list_weight_condition p V (i :: L) (d + 4 * degreeBound_1 V) (dependent_coordinate_transform p V i F) := by
  obtain ⟨A, B, C, exists_weighted_homogeneous_monic_relation, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := dependent_derivation_mem_filtration p V h1 i
  have hD : (0 : ℝ) ≤ (degreeBound_1 V : ℝ) / p := by positivity
  have h_loc_371 := witt_level_representation_bound p d _ (Nat.cast_nonneg (degreeBound_1 V))
  have hmul : ∀ a b x y, x ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 a →
      y ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 b →
        x * y ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (a + b) := fun _ _ _ _ hx hy => mul_mem_weight_filtration_add_2 hx hy
  have h_loc_12641 : dependent_derivation p V i ((V.witt_constraint_polynomials p i).coeff 0) = integer_polynomial_lift p V.Δ := by
    simp [witt_constraint_constant_coeff]
  have h_loc_11167 : dependent_derivation p V i ((V.witt_constraint_polynomials p i).coeff 1) =
      -((V.witt_constraint_polynomials p i).coeff 0 ^ (p - 1) * integer_polynomial_lift p V.Δ) := by
    simp [witt_constraint_linear_coeff]
  obtain ⟨Y, hY, h_loc_2679⟩ := iterated_transform_complexity (p := p) (E := dependent_derivation p V i)
    (δ₀ := integer_polynomial_lift p V.Δ) (ρ := (V.witt_constraint_polynomials p i).coeff 0) (ρ₁ := (V.witt_constraint_polynomials p i).coeff 1)
    (Mri_100 := fun γ => weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) h_loc_12641 h_loc_11167
    hmul (fun _ _ h => mem_weight_filtration_mono_1 p h) hD hD hD hδ hρ hE (exists_weighted_homogeneous_monic_relation i).2.1
  obtain ⟨Z, int_109⟩ : ∃ Z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      PrimeLocalAnalysis.padic_matrix_set_transform p)⁻¹) •
    ((-1) ^ p * transform_polynomial_atlas (dependent_derivation p V i) (integer_polynomial_lift p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have h_mem_616 : Z ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (d + 4 * degreeBound_1 V) := by
    have hc := elimination_bound_of_support (E := dependent_derivation p V i) (δ₀ := integer_polynomial_lift p V.Δ)
      (Mri_100 := fun γ => weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) hmul
      (fun _ _ h => mem_weight_filtration_mono_1 p h) hδ hE (exists_weighted_homogeneous_monic_relation i).1 (p - 1)
    have hc' := mem_weight_filtration_mono_1 p h_loc_371.2 hc
    rw [int_109]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else dependent_coordinate_transform p V i (A j), fun j => dependent_coordinate_transform p V i (B j),
    fun j => dependent_coordinate_transform p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact dependent_transform_mem_filtration p V h1 i (exists_weighted_homogeneous_monic_relation j).1
  · exact dependent_transform_mem_filtration p V h1 i (exists_weighted_homogeneous_monic_relation j).2.1
  · refine Submodule.add_mem _ (dependent_transform_mem_filtration p V h1 i (exists_weighted_homogeneous_monic_relation j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ h_mem_616 (mem_weight_filtration_mono_1 p h_loc_371.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact dependent_coordinate_transform_zero p V i
  · unfold dependent_coordinate_transform
    rw [atlas_transform_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finset_transform_add, finset_transform_add, map_mul_of_deriv_eq_zero _ _ _ _ (dependent_derivation_pow_prime p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [atlas_transform_factorial_formula p _ _ _ (Fact.out : p.Prime) h_loc_12641, h_loc_2679]
      simp only [↓reduceIte]
      rw [← int_109]
      ring
    · have h0 : dependent_derivation p V i ((V.witt_constraint_polynomials p j).coeff 0) = 0 := by
        simp [witt_constraint_constant_coeff, Ne.symm hji]
      have h_loc_21736 : dependent_derivation p V i ((V.witt_constraint_polynomials p j).coeff 1) = 0 := by
        simp [witt_constraint_linear_coeff, Ne.symm hji]
      rw [map_mul_of_deriv_eq_zero _ _ _ _ h0, map_mul_of_deriv_eq_zero _ _ _ _ h_loc_21736]
      simp only [hji, ↓reduceIte, add_zero]

private theorem transform_dependent_list_degree_bound (L L' : List V.dependent) {d : ℝ}
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} (h : dependent_list_weight_condition p V L' d F) :
    dependent_list_weight_condition p V (L ++ L') (d + L.length * (4 * degreeBound_1 V)) (transform_dependent_list p V L F) := by
  induction L with
  | nil => simpa [transform_dependent_list] using h
  | cons i L ih =>
    have := dependent_transform_degree_step p V i ih
    simp only [transform_dependent_list, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (degreeBound_1 V : ℝ)) =
      d + L.length * (4 * degreeBound_1 V) + 4 * degreeBound_1 V by push_cast; ring]
    exact this

end boundedness_dedekind_hypothesis

private theorem lifted_variable_mem_weight_filtration_one {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω 1 := by
  classical
  rw [transform_variable]
  simpa using variable_pow_mem_weight_filtration_1 p hω u 1

private theorem witt_constraint_coeff_bound {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : JacobianSystem ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.witt_constraint_polynomials p i).coeff 1 ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 k' (V.witt_constraint_polynomials p) ∧
      (V.witt_constraint_polynomials p i).coeff 0 ^ p ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 k' (V.witt_constraint_polynomials p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_loc_18111 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single (cone_relation_term i) 1) = 1 := by
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, cone_term_degree_eq_one]
  have h_loc_21260 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single (constant_degree_atlas i) p) = 1 := by
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, coordinate_weight_eq_inv_pow, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (cone_relation_term i), Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 ?_, mem_iff_support_weight_le.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (constant_degree_atlas i) ^ p, Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 ?_, mem_iff_support_weight_le.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_loc_18111]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_loc_18111]
    exact hk'
  · change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : V.dependent => 2) (V.witt_constraint_polynomials p) (X (cone_relation_term i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, h_loc_21260]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, h_loc_21260]
    exact hk'
  · change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : V.dependent => 2) (V.witt_constraint_polynomials p)
      (X (constant_degree_atlas i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem jacobian_atlas_bound {ι : Type} [DecidableEq ι] (V : JacobianSystem ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
    (h_loc_6280 : P ∈ weight_filtration_1 p _ _ 1 k) (h_loc_23653 : R ∈ weight_filtration_1 p _ _ 1 k) (h_loc_6642 : P ∈ weight_filtration_1 p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 k₁)
    (hrel : V.quadratic_polynomial_atlas p ^ T * (P - disjoint_average_norm_dist_bounds p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (h_loc_10125 : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0) :
    ∃ P' ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 (T * degreeBound_1 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * degreeBound_1 V) + 1) (V.witt_constraint_polynomials p) τ
        (fun _ => a * γ +
          ((T * degreeBound_1 V + Fintype.card V.dependent * (4 * degreeBound_1 V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a) 1,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, h_loc_21268⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have h_loc_21326 : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [h_loc_21268, Finset.length_toList]
    rfl
  have h_loc_12244 : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.quadratic_polynomial_atlas p ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (degreeBound_1 V) := by
    intro ω hω
    rw [quadratic_atlas_eq_frobenius]
    refine mem_weight_filtration_mono_1 p ?_ (pow_mem_weight_filtration_4 (padic_transform_degree_bound p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast delta_total_degree_le V
  have h_loc_5765 : ∀ i, dependent_derivation p V i (disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a) = 0 := by
    intro i
    rw [transform_variable, ← pow_mul, mul_comm, pow_mul]
    exact dependent_derivation_pow_prime p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have h_loc_6992 : V.quadratic_polynomial_atlas p ^ T * P ^ a =
      disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a * (V.quadratic_polynomial_atlas p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j := by
    have hg := geom_sum₂_mul P (disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.quadratic_polynomial_atlas p ^ T)) * hg
  have h_mem_1656 : S ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k + 1) :=
      mem_weight_filtration_mono_1 p (by linarith) h_loc_6280
    have hxR : disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) * R ∈
        weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k + 1) :=
      mem_weight_filtration_mono_1 p (by linarith) (mul_mem_weight_filtration_add_2 (lifted_variable_mem_weight_filtration_one p h1 u) h_loc_23653)
    refine mem_weight_filtration_mono_1 p ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hP1 m) (pow_mem_weight_filtration_4 hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : dependent_list_weight_condition p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨mul_mem_weight_filtration_add_2 h_mem_1656 (hB i 0), mul_mem_weight_filtration_add_2 h_mem_1656 (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', exists_weighted_homogeneous_monic_relation, h_ne_zero_861, hfin⟩ := transform_dependent_list_degree_bound p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => h_ne_zero_861 i (by simp [h_loc_21268])
  have h_loc_24639 : transform_dependent_list p V L (V.quadratic_polynomial_atlas p ^ T * P ^ a) =
      disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a * transform_dependent_list p V L (V.quadratic_polynomial_atlas p ^ T * R ^ a) +
        ∑ i, ((V.witt_constraint_polynomials p i).coeff 1 * B' i + (V.witt_constraint_polynomials p i).coeff 0 ^ p * C' i) := by
    rw [h_loc_6992, transform_dependent_list_add, transform_dependent_list_mul p V L h_loc_5765, hfin]
    simp [hA]
  have hk : 1 ≤ T * degreeBound_1 V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * degreeBound_1 V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * degreeBound_1 V →
      x + L.length * (4 * degreeBound_1 V) ≤ ((T * degreeBound_1 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * degreeBound_1 V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [h_loc_21326]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have h_loc_6324 : (0 : ℝ) ≤ T * degreeBound_1 V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have h_loc_17362 := transform_mem_weight_filtration_1 p V h1 L (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_12244 h1) T) (pow_mem_weight_filtration_4 h_loc_6280 a))
  have h_loc_10053 := transform_mem_weight_filtration_1 p V h1 L (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_12244 h1) T) (pow_mem_weight_filtration_4 h_loc_23653 a))
  have hwt := transform_mem_weight_filtration_1 p V hτ L (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_12244 hτ) T) (pow_mem_weight_filtration_4 h_loc_6642 a))
  refine ⟨transform_dependent_list p V L (V.quadratic_polynomial_atlas p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨mem_weight_filtration_mono_1 p (hbound _ (by linarith)) h_loc_17362, mem_weight_filtration_mono_1 p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [h_loc_21326]
      push_cast
      ring
    · rw [h_loc_24639]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (mem_weight_filtration_mono_1 p (hbound _ (by linarith)) h_loc_10053)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (witt_constraint_coeff_bound p V hk i).1))
        (mem_weight_filtration_mono_1 p (hbound _ (by linarith)) (exists_weighted_homogeneous_monic_relation i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (witt_constraint_coeff_bound p V hk i).2))
        (mem_weight_filtration_mono_1 p (hbound _ (by linarith)) (exists_weighted_homogeneous_monic_relation i).2.2))
  · rw [eval_transform_dependent_list p V z hz, map_mul, map_pow, map_pow, quadratic_atlas_eq_frobenius, map_pow, eval_integer_polynomial_lift]
    have h_ne_zero_829 : (eval z V.Δ : PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p]
      exact h_loc_10125
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_829)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_ne_zero_829)) (pow_ne_zero _ hPz))


private theorem total_degree_pderiv_le_of_le_succ {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem total_degree_det_le_card_mul_2 {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def polynomial_degree_threshold_1 (N : ℕ) : ℕ := 3 * N + N * N

private def fivefold_degree_threshold_product (N : ℕ) : ℕ := N * polynomial_degree_threshold_1 N + N * (4 * polynomial_degree_threshold_1 N)

private def polynomial_degree_parameter_2 (N a : ℕ) : ℕ := a * (N + 1) + (fivefold_degree_threshold_product N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι)

private theorem card_dependent_le {N : ℕ} (hV : V.jacobian_level_condition N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem jacobian_entry_total_degree_le {N : ℕ} (hV : V.jacobian_level_condition N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (dependency_polynomial V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (complement_jacobian V).det * integral_constraint_polynomial V := Classical.choose_spec V.mul_right_compatibility
  have dif_105 : (complement_jacobian V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have h_loc_11972 : integral_constraint_polynomial V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (integral_constraint_polynomial V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain dif_105 h_loc_11972
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((complement_jacobian V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (total_degree_det_le_card_mul_2 _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (card_dependent_le V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (total_degree_pderiv_le_of_le_succ _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem log_size_root_comparison {N : ℕ} (hV : V.jacobian_level_condition N) (hΔ : V.Δ ≠ 0) :
    degreeBound_1 V ≤ polynomial_degree_threshold_1 N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (dependency_polynomial V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => jacobian_entry_total_degree_le V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold degreeBound_1 polynomial_degree_threshold_1
  omega

end Size

private theorem null_of_index_le (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → Pol_101 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        weight_filtration_1 p (fun _ : ι => n) K ω c ≤ weight_filtration_1 p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h
    have hk' : weight_filtration_1 p (fun _ : ι => n) K 1 k ≤ weight_filtration_1 p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
      unfold associated_submodule_2
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := null_of_index_le p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem primrec_polynomial_map : Primrec polynomial_degree_threshold_1 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem primrec_polynomial_operation_1 : Primrec fivefold_degree_threshold_product :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id primrec_polynomial_map)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) primrec_polynomial_map))

private theorem primrec_polynomial_operation : Primrec₂ polynomial_degree_parameter_2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (primrec_polynomial_operation_1.comp Primrec.fst) Primrec.fst))

theorem computable_degree_bound_6 : computable_uniform_polynomial_parameters := by
  refine ⟨fivefold_degree_threshold_product, fun _ => 0, polynomial_degree_parameter_2, primrec_polynomial_operation_1.to_comp, Computable.const 0,
    primrec_polynomial_operation.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B h_loc_6280 h_loc_23653 h_loc_6642 hB hrel z hz h_loc_10125 hPz
  have hΔ : V.Δ ≠ 0 := fun h => h_loc_10125 (by simp [h])
  have hD := log_size_root_comparison V hV hΔ
  have hcard := card_dependent_le V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', eva_108⟩ :=
    jacobian_atlas_bound V k T k₁ a p τ hτ u γ P R B h_loc_6280 h_loc_23653 h_loc_6642 hB hrel z hz h_loc_10125 hPz
  refine ⟨P', null_of_index_le p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 ?_ (V.witt_constraint_polynomials p) τ ?_ _ 1 hP', eva_108⟩
  · unfold polynomial_degree_parameter_2 fivefold_degree_threshold_product
    omega
  · intro _
    have hC : T * degreeBound_1 V + Fintype.card V.dependent * (4 * degreeBound_1 V) ≤
        fivefold_degree_threshold_product N := by
      unfold fivefold_degree_threshold_product
      omega
    have hC' : ((T * degreeBound_1 V + Fintype.card V.dependent * (4 * degreeBound_1 V) : ℕ) : ℝ) ≤
        fivefold_degree_threshold_product N := by exact_mod_cast hC
    linarith

end w_arith.AbelianHeights_1
