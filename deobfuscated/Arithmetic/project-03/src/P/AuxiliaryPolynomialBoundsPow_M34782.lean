import P.FgAdjoinAndIsTranscendenceBasis_M10111

open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial MonodromySubspaceConditions exists_field_extension_of_integral)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 weighted_span_value coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero)

noncomputable section
namespace w_arith.PrimeSumEstimates.MonoidPolynomials

section GradedCoefficientSystem
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : PolynomialMonodromyData p dep) (h : ℕ)

abbrev auxiliary_polynomial_index_type : Type := AddMonoidAlgebra Z.N.toint_102.admissible_endomorphisms (Mat_100 dep)

abbrev endomorphism_algebra_map : Z.N.toint_102.admissible_endomorphisms →+* auxiliary_polynomial_index_type Z := AddMonoidAlgebra.singleZeroRingHom

theorem endomorphism_map_eq_single_zero (f : Z.N.toint_102.admissible_endomorphisms) :
    endomorphism_algebra_map Z f = AddMonoidAlgebra.single 0 f := rfl

def zero_padded_block_variable (β : RelationTerm dep) : auxiliary_polynomial_index_type Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def lift_residue_coordinates_3 (β : RelationTerm dep) : Z.N.toint_102.admissible_endomorphisms := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : RelationTerm dep) (v : ℕ) : Z.N.toint_102.admissible_endomorphisms := Z.G.thi_100 {t | t β = v}

def relation_term_weight_3 (p h : ℕ) (β : RelationTerm dep) : ℕ := p ^ β.1.2 * h

def relation_term_value_1 (β : RelationTerm dep) : auxiliary_polynomial_index_type Z :=
  ∑ v ∈ Finset.range (relation_term_weight_3 p h β + 1), (zero_padded_block_variable Z β - endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β)) ^ v *
    endomorphism_algebra_map Z (Z.ν β ^ (relation_term_weight_3 p h β - v) * slice Z β v)

def index_of_relation_term (β : RelationTerm dep) : auxiliary_polynomial_index_type Z :=
  ∑ v ∈ Finset.range (relation_term_weight_3 p h β + 1), zero_padded_block_variable Z β ^ v *
    endomorphism_algebra_map Z (Z.ν β ^ (relation_term_weight_3 p h β - v) * slice Z β v)

def is_term_list_prod (F : RelationTerm dep → auxiliary_polynomial_index_type Z) : List (RelationTerm dep) → auxiliary_polynomial_index_type Z
  | [] => 1
  | β :: l => is_term_list_prod F l * F β

theorem rho_variable_eq_sum (β : RelationTerm dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + lift_residue_coordinates_3 Z β := by
  rw [Z.generator β, lift_residue_coordinates_3, Finsupp.sum]

theorem order_measure_strict_decrease {β : RelationTerm dep} {s : Mat_100 dep} (hs : s ∈ (Z.r β).support) {γ : RelationTerm dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.support_condition_1 β s hs).1 γ hγ).2

theorem support_vanishes_at_lower_level {β j : RelationTerm dep} (hj : j.1.2 ≤ β.1.2) {s : Mat_100 dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (order_measure_strict_decrease Z hs hjs))

theorem compatible_scale_extensions_pow (β : RelationTerm dep) (n : ℕ) : CompatibleScaleExtensions Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : RelationTerm dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using CompatibleScaleExtensions.pow Z.G (Z.mat_109 β) n

theorem power_commute_slice_of_ne {j k : RelationTerm dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  commute_frame_projection Z.G (compatible_scale_extensions_pow Z k n) fun t => by simp [hjk]

theorem coefficient_commutes_with_slice (k : RelationTerm dep) {s : Mat_100 dep} {j : RelationTerm dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  commute_frame_projection Z.G (Z.translation_intertwines k s) fun t => by simp [hsj]

theorem lift_commute_slice_of_le {k j : RelationTerm dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (lift_residue_coordinates_3 Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => coefficient_commutes_with_slice Z k (support_vanishes_at_lower_level Z hj hs) v

theorem lift_coordinates_commute_pow (k j : RelationTerm dep) (n : ℕ) : Commute (lift_residue_coordinates_3 Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem residue_lifts_commute (k j : RelationTerm dep) : Commute (lift_residue_coordinates_3 Z k) (lift_residue_coordinates_3 Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem coordinate_polynomial_commutes (β : RelationTerm dep) (F : auxiliary_polynomial_index_type Z) : Commute (zero_padded_block_variable Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem relation_term_commutes {j k : RelationTerm dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (relation_term_value_1 Z h j) (endomorphism_algebra_map Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [rho_variable_eq_sum]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (coordinate_polynomial_commutes Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using lift_coordinates_commute_pow Z j k 1) (residue_lifts_commute Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (lift_coordinates_commute_pow Z k j _).symm
  · exact Commute.add_right (by simpa using (power_commute_slice_of_ne Z hjk 1 v).symm)
      (lift_commute_slice_of_le Z hj v).symm

theorem slice_mul_nu (β : RelationTerm dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.thi_100 {t | t β + 1 = v} := by
  rw [slice, projection_mul_eq_mul_shifted_projection Z.G (Z.mat_109 β)]
  congr 2
  ext t; simp

theorem slice_weight_identity (β : RelationTerm dep) :
    relation_term_value_1 Z h β * endomorphism_algebra_map Z (Z.ϱ (MvPolynomial.X β)) = zero_padded_block_variable Z β * relation_term_value_1 Z h β -
      (zero_padded_block_variable Z β - endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β)) ^ (relation_term_weight_3 p h β + 1) *
        endomorphism_algebra_map Z (slice Z β (relation_term_weight_3 p h β)) := by
  set A := zero_padded_block_variable Z β - endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β) with hA
  set T := relation_term_weight_3 p h β
  have h_mem_588 : Commute (endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β)) (relation_term_value_1 Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (coordinate_polynomial_commutes Z β _).symm (Commute.refl _)) v
    · exact lift_coordinates_commute_pow Z β β _
    · exact lift_commute_slice_of_le Z le_rfl v
  have h_loc_6260 : relation_term_value_1 Z h β * endomorphism_algebra_map Z (Z.ν β) =
      A * relation_term_value_1 Z h β - A ^ (T + 1) * endomorphism_algebra_map Z (slice Z β T) := by
    simp only [relation_term_value_1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * endomorphism_algebra_map Z (Z.ν β ^ (T - 0) * slice Z β 0) * endomorphism_algebra_map Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, slice_mul_nu]
      simp [frame_matrix_empty]
    have hT : A * (A ^ T * endomorphism_algebra_map Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * endomorphism_algebra_map Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * endomorphism_algebra_map Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          endomorphism_algebra_map Z (Z.ν β)
        = A ^ (u + 1) * endomorphism_algebra_map Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * endomorphism_algebra_map Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [slice_mul_nu, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * endomorphism_algebra_map Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [rho_variable_eq_sum, map_add, mul_add, h_loc_6260, ← h_mem_588.eq, hA]
  noncomm_ring

theorem term_product_append (F : RelationTerm dep → auxiliary_polynomial_index_type Z) (l₁ l₂ : List (RelationTerm dep)) :
    is_term_list_prod Z F (l₁ ++ l₂) = is_term_list_prod Z F l₂ * is_term_list_prod Z F l₁ := by
  induction l₁ with
  | nil => simp [is_term_list_prod]
  | cons β l ih => simp [is_term_list_prod, ih, mul_assoc]

theorem commute_term_list_prod (F : RelationTerm dep → auxiliary_polynomial_index_type Z) (x : auxiliary_polynomial_index_type Z) (l : List (RelationTerm dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (is_term_list_prod Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def relation_endomorphism (l : List (RelationTerm dep)) (x : RelationTerm dep → ℕ) : Z.N.toint_102.admissible_endomorphisms :=
  (l.map fun β => Z.ν β ^ x β).prod

def relation_term_combination (l : List (RelationTerm dep)) (x : RelationTerm dep → ℕ) : Mat_100 dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem generator_powers_commute (β γ : RelationTerm dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem relation_endomorphism_add (l : List (RelationTerm dep)) (x y : RelationTerm dep → ℕ) :
    relation_endomorphism Z l (x + y) = relation_endomorphism Z l x * relation_endomorphism Z l y := by
  induction l with
  | nil => simp [relation_endomorphism]
  | cons β l ih =>
    simp only [relation_endomorphism, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact generator_powers_commute Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem relation_endomorphism_perm {l₁ l₂ : List (RelationTerm dep)} (hl : l₁.Perm l₂) (x : RelationTerm dep → ℕ) :
    relation_endomorphism Z l₁ x = relation_endomorphism Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    generator_powers_commute Z β γ _ _))

theorem exists_compatible_scale (l : List (RelationTerm dep)) (x : RelationTerm dep → ℕ) :
    ∃ δ, CompatibleScaleExtensions Z.G (relation_endomorphism Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [relation_endomorphism]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show CompatibleScaleExtensions Z.G (Z.ν β ^ x β * relation_endomorphism Z l x) _ from
      (compatible_scale_extensions_pow Z β (x β)).mul Z.G hδ⟩

theorem single_power_commutes_with_sum {β γ : RelationTerm dep} (h_arg_3275 : β ≠ γ) (m : Mat_100 dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (index_of_relation_term Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((coordinate_polynomial_commutes Z γ _).symm).pow_right v
  · rw [endomorphism_map_eq_single_zero]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((generator_powers_commute Z β γ _ _).mul_right (power_commute_slice_of_ne Z h_arg_3275.symm k v))

theorem graded_matrix_coefficient_formula (β : RelationTerm dep) (u : RelationTerm dep → ℕ) :
    index_of_relation_term Z h β * endomorphism_algebra_map Z (Z.G.π u) = if u β ≤ relation_term_weight_3 p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (relation_term_weight_3 p h β - u β)) *
        endomorphism_algebra_map Z (Z.G.π u) else 0 := by
  classical
  have h_loc_5629 : ∀ v, zero_padded_block_variable Z β ^ v * endomorphism_algebra_map Z (Z.ν β ^ (relation_term_weight_3 p h β - v) * slice Z β v) *
      endomorphism_algebra_map Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (relation_term_weight_3 p h β - u β)) * endomorphism_algebra_map Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, frame_projection_mul]
    by_cases wed_100 : u β = v
    · subst wed_100
      simp only [Set.mem_ofPred_eq, ite_true, zero_padded_block_variable, AddMonoidAlgebra.single_pow, one_pow,
        endomorphism_map_eq_single_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [wed_100]
  rw [index_of_relation_term, Finset.sum_mul]
  simp only [h_loc_5629]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem relation_combination_commutes (u : RelationTerm dep → ℕ) (l : List (RelationTerm dep)) (hl : l.Nodup) :
    is_term_list_prod Z (index_of_relation_term Z h) l * endomorphism_algebra_map Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ relation_term_weight_3 p h β then AddMonoidAlgebra.single (relation_term_combination l u)
        (relation_endomorphism Z l fun β => relation_term_weight_3 p h β - u β) * endomorphism_algebra_map Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [is_term_list_prod, relation_term_combination, relation_endomorphism, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [is_term_list_prod, mul_assoc, graded_matrix_coefficient_formula]
    by_cases hβ : u β ≤ relation_term_weight_3 p h β
    · rw [ite_eq_left hβ]
      have hc := commute_term_list_prod Z (index_of_relation_term Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (relation_term_weight_3 p h β - u β))) l
        fun γ hγ => (single_power_commutes_with_sum Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases h_mem_588 : ∀ γ ∈ l, u γ ≤ relation_term_weight_3 p h γ
      · have szp_100 : ∀ γ ∈ β :: l, u γ ≤ relation_term_weight_3 p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, h_mem_588 γ hγ]
        rw [ite_eq_left h_mem_588, ite_eq_left szp_100, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [relation_term_combination, relation_endomorphism]
      · rw [ite_eq_right h_mem_588, ite_eq_right fun h' => h_mem_588 fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def auxiliary_polynomial_bounds_pow (dep : ι → ℕ) : List (RelationTerm dep) :=
  (Finset.univ : Finset (RelationTerm dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def graded_matrix_coefficient : auxiliary_polynomial_index_type Z := is_term_list_prod Z (relation_term_value_1 Z h) (auxiliary_polynomial_bounds_pow dep)

omit [DecidableEq ι] in
theorem relation_terms_perm_univ : (auxiliary_polynomial_bounds_pow dep).Perm (Finset.univ : Finset (RelationTerm dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem auxiliary_polynomial_bounds_nodup : (auxiliary_polynomial_bounds_pow dep).Nodup := relation_terms_perm_univ.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem mem_relation_term_list (β : RelationTerm dep) : β ∈ auxiliary_polynomial_bounds_pow dep :=
  relation_terms_perm_univ.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem relation_term_list_pairwise_ordered : (auxiliary_polynomial_bounds_pow dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : RelationTerm dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (RelationTerm dep)).toList
  unfold auxiliary_polynomial_bounds_pow
  simpa using this

theorem relation_term_list_to_finset : (auxiliary_polynomial_bounds_pow dep).toFinset = Finset.univ := by
  ext β; simp [mem_relation_term_list]


def prime_family_weight (p : ℕ) (β : RelationTerm dep) : ι → ℝ := fun l => coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem support_avoids_insert {β : RelationTerm dep} {S : Finset (RelationTerm dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : Mat_100 dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := order_measure_strict_decrease Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section h_arg_11081
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : RelationTerm dep → V)

theorem coordinate_satisfies_weight_condition (β : RelationTerm dep) (S : Finset (RelationTerm dep)) :
    relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt S) (zero_padded_block_variable Z β) (wt β) :=
  relation_action_variable β

theorem algebra_map_preserves_relation_action {β : RelationTerm dep} {S : Finset (RelationTerm dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt S) (endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β)) x := by
  rw [lift_residue_coordinates_3, map_sum]
  refine relation_action_condition_sum _ fun s hs => ?_
  rw [endomorphism_map_eq_single_zero]
  refine relation_action_constant (Z.translation_intertwines β s) fun t => ?_
  rw [weighted_sum_add_finsupp wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem weight_of_generator_pow_mul_slice {β : RelationTerm dep} {S : Finset (RelationTerm dep)} (hβ : β ∉ S) (k v : ℕ) :
    relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S))
      (endomorphism_algebra_map Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : relation_action_condition Z.G wt (weighted_relation_sum wt (insert β S)) (weighted_relation_sum wt (insert β S))
      (endomorphism_algebra_map Z (Z.ν β ^ k)) 0 := by
    rw [endomorphism_map_eq_single_zero]
    exact relation_action_constant (compatible_scale_extensions_pow Z β k) fun t => by
      rw [weighted_sum_add_single_1 wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S))
      (endomorphism_algebra_map Z (slice Z β v)) (-(v • wt β)) := by
    rw [endomorphism_map_eq_single_zero, slice]
    exact relation_action_constant_1 fun t ht => by
      rw [weighted_sum_insert wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem weighted_sum_insert_relation {β : RelationTerm dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (RelationTerm dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S)) (relation_term_value_1 Z h β) 0 := by
  have hA := (coordinate_satisfies_weight_condition Z wt β (insert β S)).fg_adjoin_and_is_transcendence_basis
    (algebra_map_preserves_relation_action Z wt (fun s hs => support_avoids_insert Z hS hs) hwt)
  refine relation_action_condition_sum _ fun v _ => ((hA.pow v).mul (weight_of_generator_pow_mul_slice Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem relation_action_insert (β : RelationTerm dep) {S : Finset (RelationTerm dep)} (hβ : β ∉ S) :
    relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S)) (index_of_relation_term Z h β) 0 :=
  relation_action_condition_sum _ fun v _ => (((coordinate_satisfies_weight_condition Z wt β (insert β S)).pow v).mul
    (weight_of_generator_pow_mul_slice Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem relation_action_insert_ordered {β : RelationTerm dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (RelationTerm dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S))
      (relation_term_value_1 Z h β - index_of_relation_term Z h β) (wt β) := by
  have hd := fun s hs => support_avoids_insert Z hS (β := β) (s := s) hs
  have hB := coordinate_satisfies_weight_condition Z wt β (insert β S)
  have hA := hB.fg_adjoin_and_is_transcendence_basis (algebra_map_preserves_relation_action Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : relation_action_condition Z.G wt (weighted_relation_sum wt (insert β S)) (weighted_relation_sum wt (insert β S))
      (zero_padded_block_variable Z β - endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β) - zero_padded_block_variable Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact relation_action_zero.fg_adjoin_and_is_transcendence_basis (algebra_map_preserves_relation_action Z wt hd hwt)
  rw [relation_term_value_1, index_of_relation_term, ← Finset.sum_sub_distrib]
  refine relation_action_condition_sum _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.relation_action_pow hB hAB v).mul (weight_of_generator_pow_mul_slice Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem relation_terms_nodup_induction (F : RelationTerm dep → auxiliary_polynomial_index_type Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S)) (F β) 0)
    (l : List (RelationTerm dep)) : ∀ S : Finset (RelationTerm dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (S ∪ l.toFinset)) (is_term_list_prod Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [is_term_list_prod] using (relation_action_one_of_le fun _ => le_rfl :
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS h_le_702 h_loc_9611
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h_le_702
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) h_le_702.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h_le_702.1 b hb, h_loc_9611 γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => h_loc_9611 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [is_term_list_prod] using hl.mul hβ

theorem relation_action_induction (F F₀ : RelationTerm dep → auxiliary_polynomial_index_type Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (RelationTerm dep)) : ∀ S : Finset (RelationTerm dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      relation_action_condition Z.G wt (weighted_relation_sum wt S) (weighted_relation_sum wt (S ∪ l.toFinset))
        (is_term_list_prod Z F l - is_term_list_prod Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [is_term_list_prod] using relation_action_zero
  | cons β l ih =>
    intro S hnd hS h_le_702 h_loc_9611
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h_le_702
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have h_le_6124 : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [h_le_702.1 b hb, h_loc_9611 γ hγ b (List.mem_cons_of_mem _ hb)]
    have h_loc_5999 := hS β (by simp)
    have h_le_4177 : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => h_loc_9611 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem h_le_702.2 h_le_6124
    have h₂ := relation_terms_nodup_induction Z wt F₀ hF₀ l (insert β S) hnd.2 hmem h_le_702.2 h_le_6124
    rw [e] at h₁ h₂
    have split : is_term_list_prod Z F (β :: l) - is_term_list_prod Z F₀ (β :: l) =
        (is_term_list_prod Z F l - is_term_list_prod Z F₀ l) * F β + is_term_list_prod Z F₀ l * (F β - F₀ β) := by
      simp only [is_term_list_prod]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S h_loc_5999 h_le_4177)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S h_loc_5999 h_le_4177)).mono (le_of_eq (add_zero _).symm))

theorem weighted_sum_zero
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    relation_action_condition Z.G wt (weighted_relation_sum wt ∅) (weighted_relation_sum wt Finset.univ) (graded_matrix_coefficient Z h) 0 := by
  have := relation_terms_nodup_induction Z wt (relation_term_value_1 Z h)
    (fun β _ hβ hS => weighted_sum_insert_relation Z h wt (hwt β) hβ hS) (auxiliary_polynomial_bounds_pow dep) ∅ auxiliary_polynomial_bounds_nodup
    (by simp) relation_term_list_pairwise_ordered (by simp)
  rwa [Finset.empty_union, relation_term_list_to_finset] at this
end h_arg_11081

end GradedCoefficientSystem
end w_arith.PrimeSumEstimates.MonoidPolynomials
