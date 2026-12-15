module
public import P.WittLiftSubtractionCompatibility_M59692
public import P.ExistsIntegralCoordinates_M34380
public import P.AnalyticLocalSection_M07082

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.cone_polynomial_condition_2
open MvPolynomial

theorem valuation_subring_nat_cast_le_one_1 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem valuation_linear_combination_le_1 {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem valuation_mul_le_of_mem {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem valuation_prime_and_j_constant_eq_one {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_loc_17970 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (valuation_subring_nat_cast_le_one_1 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) h_loc_17970
  simp at this

theorem eval_aut_of_coeff_fixed {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure AnalyticSubgroupChart (S : SmoothHomogeneousPresentation) (O : ValuationSubring S.E) extends AnalyticLocalSection S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.FieldValuedPoint S.E)
  G₀ : AddSubgroup (S.G.FieldValuedPoint S.E)
  n_ne_zero : n ≠ 0
  eval_eq_coordinate : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.BaseChangeCompatibility x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.FieldValuedPoint S.E,
    p'.BaseChangeCompatibility (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).BaseChangeCompatibility y → y o = 1 →
      eval y (f o) ≠ 0 → p'.BaseChangeCompatibility fun l => eval y (f l)

namespace AnalyticSubgroupChart
variable {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E} (R : AnalyticSubgroupChart S O)

def vanishing_of_homogeneous_saturation (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (exists_integral_coordinates O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem homogeneous_coordinate_mem_conjugate_field (l i : Fin (S.r + 1)) : R.vanishing_of_homogeneous_saturation l i ∈ O :=
  (exists_integral_coordinates O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def polynomial_expression_bound_map_of_monomials (l i : Fin (S.r + 1)) : S.E := R.vanishing_of_homogeneous_saturation l i - R.e l * R.vanishing_of_homogeneous_saturation R.o i

theorem linear_mem_lifts_of_bounded (l i : Fin (S.r + 1)) : R.polynomial_expression_bound_map_of_monomials l i ∈ O :=
  sub_mem (R.homogeneous_coordinate_mem_conjugate_field l i) (mul_mem (R.integral l) (R.homogeneous_coordinate_mem_conjugate_field R.o i))

def exists_bounded_degree_map (X : S.G.FieldValuedPoint S.E) : S.G.FieldValuedPoint S.E :=
  open Classical in
  if h : ∃ Y : S.G.FieldValuedPoint S.E, Y.BaseChangeCompatibility fun l => eval (R.exists_embedding_tensor_retraction X) (R.f l) then h.choose else 0

def field_tower_derivation_property_of_uniformity (X : S.G.FieldValuedPoint S.E) : O.ValueGroup := R.size (R.exists_bounded_degree_map X)

theorem approx {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.exists_embedding_tensor_retraction X) (R.f l) - R.e l - ∑ i, R.vanishing_of_homogeneous_saturation l i * (R.exists_embedding_tensor_retraction X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (exists_integral_coordinates O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.exists_embedding_tensor_retraction X - R.e) hX.size_lt_one.le ((R.size_le_iff_forall _ _).1 le_rfl)
  simpa [vanishing_of_homogeneous_saturation, R.eval_eq_coordinate] using h

theorem valuation_eval_sub_le_size {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.exists_embedding_tensor_retraction X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.size_lt_one.le)
  have h2 := valuation_linear_combination_le_1 O (R.homogeneous_coordinate_mem_conjugate_field l) ((R.size_le_iff_forall X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem valuation_eval_sub_one_le_size {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) :
    O.valuation (eval (R.exists_embedding_tensor_retraction X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.reindex_auxiliary_polynomial.2.1] using R.valuation_eval_sub_le_size hX R.o

theorem valuation_eval_eq_one_1 {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) :
    O.valuation (eval (R.exists_embedding_tensor_retraction X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.valuation_eval_sub_one_le_size hX) hX.size_lt_one
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem projective_chart_eval_ne_zero {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) : eval (R.exists_embedding_tensor_retraction X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.valuation_eval_eq_one_1 hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem coordinate_map_eq {X Y : S.G.FieldValuedPoint S.E} (hY : Y.BaseChangeCompatibility fun l => eval (R.exists_embedding_tensor_retraction X) (R.f l)) : R.exists_bounded_degree_map X = Y := by
  have h : ∃ Y : S.G.FieldValuedPoint S.E, Y.BaseChangeCompatibility fun l => eval (R.exists_embedding_tensor_retraction X) (R.f l) := ⟨Y, hY⟩
  rw [exists_bounded_degree_map, dif_pos h]
  exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext h.choose_spec hY

theorem bounded_degree_map_spec {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) :
    (R.exists_bounded_degree_map X).BaseChangeCompatibility (fun l => eval (R.exists_embedding_tensor_retraction X) (R.f l)) ∧ R.exists_bounded_degree_map X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.is_unit_of_invertible_change.1 hX.is_unit_of_invertible_change.2 (R.projective_chart_eval_ne_zero hX)
  rw [R.coordinate_map_eq hp']
  exact ⟨hp', hsub⟩

theorem bounded_degree_map_eq_of_sub_mem {X X' : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (hX' : R.projective_point_field_condition X')
    (hs : X' - X ∈ R.S₀) : R.exists_bounded_degree_map X' = R.exists_bounded_degree_map X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.is_unit_of_invertible_change.1 hX.is_unit_of_invertible_change.2 (R.projective_chart_eval_ne_zero hX)
  have h := hinv (X' - X) hs (R.exists_embedding_tensor_retraction X') (by simpa using hX'.is_unit_of_invertible_change.1) hX'.is_unit_of_invertible_change.2 (R.projective_chart_eval_ne_zero hX')
  rw [R.coordinate_map_eq hp', R.coordinate_map_eq h]

theorem normalized_eval_eq {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) :
    (R.exists_bounded_degree_map X).BaseChangeCompatibility (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X)) ∧ R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X) R.o = 1 ∧
      R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X) = fun l => (eval (R.exists_embedding_tensor_retraction X) (R.f R.o))⁻¹ * eval (R.exists_embedding_tensor_retraction X) (R.f l) := by
  have eva_108 := R.projective_chart_eval_ne_zero hX
  have hh := (R.bounded_degree_map_spec hX hG).1.smul (inv_ne_zero eva_108)
  have ho : ((eval (R.exists_embedding_tensor_retraction X) (R.f R.o))⁻¹ • fun l => eval (R.exists_embedding_tensor_retraction X) (R.f l)) R.o = 1 := by
    simp [eva_108]
  have hc := R.retraction_of_witness hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem embedding_error_le_sq {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X) l - R.e l - ∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction X i - R.e i)) ≤
      R.size X * R.size X := by
  have eva_108 := R.projective_chart_eval_ne_zero hX
  have hvo := R.valuation_eval_eq_one_1 hX
  set γ := R.size X
  set definable_of_prime_presentations := eval (R.exists_embedding_tensor_retraction X) (R.f R.o)
  set BoundedLieFiltration := eval (R.exists_embedding_tensor_retraction X) (R.f l)
  set al := ∑ i, R.vanishing_of_homogeneous_saturation l i * (R.exists_embedding_tensor_retraction X i - R.e i)
  set finite_maximal_orbit_subsets := ∑ i, R.vanishing_of_homogeneous_saturation R.o i * (R.exists_embedding_tensor_retraction X i - R.e i)
  have hγ : γ ≤ 1 := hX.size_lt_one.le
  have h_le_741 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have h_loc_14562 : O.valuation (BoundedLieFiltration - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (definable_of_prime_presentations - 1 - finite_maximal_orbit_subsets) ≤ γ * γ := by simpa [R.reindex_auxiliary_polynomial.2.1] using R.approx hX R.o
  have dependent_of_height_axioms : O.valuation al ≤ γ := valuation_linear_combination_le_1 O (R.homogeneous_coordinate_mem_conjugate_field l) ((R.size_le_iff_forall X _).1 le_rfl)
  have hao : O.valuation finite_maximal_orbit_subsets ≤ γ := valuation_linear_combination_le_1 O (R.homogeneous_coordinate_mem_conjugate_field R.o) ((R.size_le_iff_forall X _).1 le_rfl)
  have h_le_883 : O.valuation (definable_of_prime_presentations - 1) ≤ γ := R.valuation_eval_sub_one_le_size hX
  have hsum : ∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction X i - R.e i) = al - R.e l * finite_maximal_orbit_subsets := by
    show ∑ i, (R.vanishing_of_homogeneous_saturation l i - R.e l * R.vanishing_of_homogeneous_saturation R.o i) * (R.exists_embedding_tensor_retraction X i - R.e i) =
      ∑ i, R.vanishing_of_homogeneous_saturation l i * (R.exists_embedding_tensor_retraction X i - R.e i) - R.e l * ∑ i, R.vanishing_of_homogeneous_saturation R.o i * (R.exists_embedding_tensor_retraction X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X) l - R.e l - ∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction X i - R.e i) =
      definable_of_prime_presentations⁻¹ * ((BoundedLieFiltration - R.e l - al) - R.e l * (definable_of_prime_presentations - 1 - finite_maximal_orbit_subsets) - (al - R.e l * finite_maximal_orbit_subsets) * (definable_of_prime_presentations - 1)) := by
    rw [hsum, (R.normalized_eval_eq hX hG).2.2]
    have hinv : definable_of_prime_presentations⁻¹ * definable_of_prime_presentations = 1 := inv_mul_cancel₀ eva_108
    dsimp only
    linear_combination (R.e l + al - R.e l * finite_maximal_orbit_subsets) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le h_loc_14562 (valuation_mul_le_of_mem O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le dependent_of_height_axioms (valuation_mul_le_of_mem O (R.integral l) hao)) h_le_883

theorem bounded_degree_map_size_le {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) :
    R.projective_point_field_condition (R.exists_bounded_degree_map X) ∧ R.size (R.exists_bounded_degree_map X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.embedding_error_le_sq hX hG l) (mul_le_of_le_one_left' hX.size_lt_one.le)
    have h2 := valuation_linear_combination_le_1 O (R.linear_mem_lifts_of_bounded l) ((R.size_le_iff_forall X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.normalized_eval_eq hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.size_lt_one⟩, (R.size_le_iff_forall _ _).2 hle⟩

theorem map_mem_of_mem_1 {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) : R.exists_bounded_degree_map X ∈ R.G₀ := by
  have h := R.le (R.bounded_degree_map_spec hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem subspace_weight_zero_of_residue_zero : R.exists_bounded_degree_map 0 = 0 := by
  apply R.coordinate_map_eq
  rw [AnalyticLocalSection.retraction_zero]
  simpa [R.eval_eq_coordinate] using R.zero_base_change

theorem torsion_measure_zero : R.field_tower_derivation_property_of_uniformity 0 = 0 := by
  rw [field_tower_derivation_property_of_uniformity, subspace_weight_zero_of_residue_zero, AnalyticLocalSection.size_zero_1]

theorem adjacent_norm_difference_le {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) : R.field_tower_derivation_property_of_uniformity X ≤ R.size X :=
  (R.bounded_degree_map_size_le hX hG).2

theorem coordinates_arithmetic_action (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.FieldValuedPoint S.E} {y} (hY : Y.BaseChangeCompatibility y) (hy : y R.o = 1) :
    R.exists_embedding_tensor_retraction (S.arithmeticAction_1 τ Y) = fun l => τ (y l) :=
  R.retraction_of_witness (S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem bounded_map_fixed_by_arithmetic_action (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.FieldValuedPoint S.E}
    (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (hs : S.arithmeticAction_1 τ X - X ∈ R.S₀) : S.arithmeticAction_1 τ (R.exists_bounded_degree_map X) = R.exists_bounded_degree_map X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.is_unit_of_invertible_change.1 hX.is_unit_of_invertible_change.2 (R.projective_chart_eval_ne_zero hX)
  have h_le_4907 : (S.arithmeticAction_1 τ X).BaseChangeCompatibility fun l => τ (R.exists_embedding_tensor_retraction X l) :=
    S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.is_unit_of_invertible_change.1
  have h_loc_22393 : (X + (S.arithmeticAction_1 τ X - X)).BaseChangeCompatibility fun l => τ (R.exists_embedding_tensor_retraction X l) := by
    simpa using h_le_4907
  have ho : (fun l => τ (R.exists_embedding_tensor_retraction X l)) R.o = 1 := by simp [hX.is_unit_of_invertible_change.2]
  have hfo : eval (fun l => τ (R.exists_embedding_tensor_retraction X l)) (R.f R.o) ≠ 0 := by
    rw [eval_aut_of_coeff_fixed τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.projective_chart_eval_ne_zero hX)
  have h := hinv _ hs _ h_loc_22393 ho hfo
  simp only [eval_aut_of_coeff_fixed τ _ (hτ _)] at h
  rw [R.coordinate_map_eq hp']
  exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem exists_invariant_representative (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.arithmeticAction_1 τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.field_tower_derivation_property_of_uniformity X := by
  obtain ⟨l, hl⟩ := R.exists_coord_valuation_eq_size (R.exists_bounded_degree_map X)
  have hc := R.normalized_eval_eq hX hG
  refine ⟨R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.coordinates_arithmetic_action τ hc.1 hc.2.1
  rw [R.bounded_map_fixed_by_arithmetic_action τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem mul_mem_lattice_iff_smul_eq_zero {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) :
    R.exists_bounded_degree_map (R.n • X) = R.exists_bounded_degree_map (R.exists_bounded_degree_map X) := by
  refine R.bounded_degree_map_eq_of_sub_mem (R.bounded_degree_map_size_le hX hG).1 (R.map_mem_of_mem_1 hX hG) (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.bounded_degree_map_spec hX hG).2

theorem torsion_measure_nsmul_le {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) : R.field_tower_derivation_property_of_uniformity (R.n • X) ≤ R.field_tower_derivation_property_of_uniformity X := by
  rw [field_tower_derivation_property_of_uniformity, field_tower_derivation_property_of_uniformity, R.mul_mem_lattice_iff_smul_eq_zero hX hG]
  exact (R.bounded_degree_map_size_le (R.bounded_degree_map_size_le hX hG).1 (R.map_mem_of_mem_1 hX hG)).2

theorem torsion_measure_nsmul_eq_of_periodic {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.field_tower_derivation_property_of_uniformity (R.n • X) = R.field_tower_derivation_property_of_uniformity X := by
  have hk : ∀ k (Y : S.G.FieldValuedPoint S.E), R.projective_point_field_condition Y → Y ∈ R.G₀ → R.field_tower_derivation_property_of_uniformity ((R.n ^ k) • Y) ≤ R.field_tower_derivation_property_of_uniformity Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY h_loc_23661
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hY R.n).1 (R.G₀.nsmul_mem h_loc_23661 _)) (R.torsion_measure_nsmul_le hY h_loc_23661)
  refine le_antisymm (R.torsion_measure_nsmul_le hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem bounded_map_nsmul_commute {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.exists_bounded_degree_map (R.n • p • X) = R.exists_bounded_degree_map (p • R.exists_bounded_degree_map X) := by
  refine R.bounded_degree_map_eq_of_sub_mem (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ (R.bounded_degree_map_size_le hX hG).1 p).1 (R.G₀.nsmul_mem (R.map_mem_of_mem_1 hX hG) _)
    (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.bounded_degree_map_spec hX hG).2) _

theorem torsion_measure_nsmul_le_max_mul {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.field_tower_derivation_property_of_uniformity (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.field_tower_derivation_property_of_uniformity X) * R.field_tower_derivation_property_of_uniformity X := by
  have hQ := (R.bounded_degree_map_size_le hX hG).1
  rw [field_tower_derivation_property_of_uniformity, R.bounded_map_nsmul_commute hX hG p]
  exact le_trans (R.bounded_degree_map_size_le (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hQ p).1 (R.G₀.nsmul_mem (R.map_mem_of_mem_1 hX hG) _)).2 (AnalyticLocalSection.projective_point_field_condition.size_nsmul_le_max_mul _ hQ p)

theorem valuation_mul_measure_le_measure_nsmul {X : S.G.FieldValuedPoint S.E} (hX : R.projective_point_field_condition X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.field_tower_derivation_property_of_uniformity (R.n • X) = R.field_tower_derivation_property_of_uniformity X) (hp : R.field_tower_derivation_property_of_uniformity X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.field_tower_derivation_property_of_uniformity X ≤ R.field_tower_derivation_property_of_uniformity (R.n • p • X) := by
  set γ := R.field_tower_derivation_property_of_uniformity X with h_arg_3359
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.exists_bounded_degree_map X
  have hQ := (R.bounded_degree_map_size_le hX hG).1
  have h_loc_4582 := R.map_mem_of_mem_1 hX hG
  have hpQ := (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hQ p).1
  have h_loc_1901 := R.G₀.nsmul_mem h_loc_4582 p
  have h_loc_14981 : γ ≤ 1 := hQ.size_lt_one.le
  have log_height_le_of_size_bound : R.size (p • Q) ≤ γ := le_trans (AnalyticLocalSection.projective_point_field_condition.size_nsmul_le_max_mul _ hQ p)
    (mul_le_of_le_one_left' (max_le (valuation_subring_nat_cast_le_one_1 O p) h_loc_14981))
  have h_ne_zero_705 : R.size (R.exists_bounded_degree_map Q) = γ := by rw [← hn, field_tower_derivation_property_of_uniformity, R.mul_mem_lattice_iff_smul_eq_zero hX hG]
  obtain ⟨l, hl⟩ := R.exists_coord_valuation_eq_size (R.exists_bounded_degree_map Q)
  have h1 := (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hQ p).2
  have h2 := le_trans (R.embedding_error_le_sq hpQ h_loc_1901 l) (mul_le_mul' log_height_le_of_size_bound log_height_le_of_size_bound)
  have h3 := R.embedding_error_le_sq hQ h_loc_4582 l
  have hmid : O.valuation (∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction (p • Q) i - R.e i - p * (R.exists_embedding_tensor_retraction Q i - R.e i))) ≤ γ * γ :=
    valuation_linear_combination_le_1 O (R.linear_mem_lifts_of_bounded l) h1
  have local_valuation_transfer_of_variable_family : R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map (p • Q)) l - R.e l - p * (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map Q) l - R.e l) =
      (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map (p • Q)) l - R.e l - ∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction (p • Q) i - R.e i)) +
      ∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction (p • Q) i - R.e i - p * (R.exists_embedding_tensor_retraction Q i - R.e i)) -
      p * (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map Q) l - R.e l - ∑ i, R.polynomial_expression_bound_map_of_monomials l i * (R.exists_embedding_tensor_retraction Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have h_loc_18716 : O.valuation (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map (p • Q)) l - R.e l - p * (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map Q) l - R.e l)) ≤ γ * γ := by
    rw [local_valuation_transfer_of_variable_family]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (valuation_mul_le_of_mem O (natCast_mem O p) h3)
  have h_loc_15676 : O.valuation ((p : S.E) * (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, h_ne_zero_705]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt h_loc_18716 (h_loc_15676 ▸ hlt))
  rw [field_tower_derivation_property_of_uniformity, R.bounded_map_nsmul_commute hX hG p, ← h_loc_15676, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.exists_embedding_tensor_retraction (R.exists_bounded_degree_map (p • Q)) l - R.e l)) (Finset.mem_univ l)

end AnalyticSubgroupChart

theorem eq_zero_at_card_of_strict_descent {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (h_mem_1416 : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have eva_108 : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (h_mem_1416 j (eva_108 j (by omega))) (ih h (by omega))
      · subst h; exact h_mem_1416 i (eva_108 i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (eva_108 i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem AnalyticSubgroupChart.exists_lipschitz_remainder {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E} (R : AnalyticSubgroupChart S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_loc_17970 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_loc_20058 : valuation_inertia_condition O p I) : ∃ K : ℕ, ∀ (w : S.G.FieldValuedPoint S.E) (a : ℕ), w ∈ R.G₀ → R.projective_point_field_condition w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.arithmeticAction_1 τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨h_loc_20058.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_subring_nat_cast_le_one_1 O t)) h_loc_17970
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.FieldValuedPoint S.E := fun i => p ^ i • w with h_loc_21112
  have h_loc_4101 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.projective_point_field_condition (X i) := fun i => (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hw _).1
  have h_loc_13668 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_loc_21112, pow_succ, smul_smul, mul_comm]
  have h_loc_1030 : ∀ i, ∀ τ ∈ I, S.arithmeticAction_1 τ (X i) - X i ∈ R.S₀ := fun i τ h_loc_13156 => by
    simp only [h_loc_21112, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_loc_13156) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_loc_21112]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.field_tower_derivation_property_of_uniformity (X i) with h_arg_13208
  have hn : ∀ i, R.field_tower_derivation_property_of_uniformity (R.n • X i) = R.field_tower_derivation_property_of_uniformity (X i) := fun i => R.torsion_measure_nsmul_eq_of_periodic (hXs i) (h_loc_4101 i) hj (hper i)
  have exists_square_parameter_configuration : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.torsion_measure_nsmul_le_max_mul (hXs i) (h_loc_4101 i) p
    rw [← h_loc_13668, hn (i + 1)] at h
    exact h
  have h_lt_299 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.adjacent_norm_difference_le (hXs i) (h_loc_4101 i)) (hXs i).size_lt_one
  have h_mem_1416 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (exists_square_parameter_configuration i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_loc_17970 (h_lt_299 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using exists_square_parameter_configuration i) zero_le'
  have product_index_transfer : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_loc_24386 : X i = 0 := by
      simp only [h_loc_21112]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [h_arg_13208, h_loc_24386, R.torsion_measure_zero]
  have h_loc_3939 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have hei_109 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.valuation_mul_measure_le_measure_nsmul (hXs (i + k)) (h_loc_4101 (i + k)) p (hn (i + k)) ih.2
        rw [← h_loc_13668, hn (i + k + 1)] at hl
        refine ⟨fun h_loc_8439 => ?_, lt_trans (h_mem_1416 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (h_loc_8439 ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact h_loc_3939 h
        · exact ih.1 h
    exact (key a).1 (product_index_transfer (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨hei_109 i h0, (h_lt_299 i).le, R.exists_invariant_representative I hI (hXs i) (h_loc_4101 i) (h_loc_1030 i)⟩
  have hK := eq_zero_at_card_of_strict_descent V _ h_loc_20058 hmem h_mem_1416 hz
  set K := h_loc_20058.toFinset.card
  have hps := R.bounded_degree_map_size_le (hXs K) (h_loc_4101 K)
  have h0 : R.exists_bounded_degree_map (X K) = 0 := AnalyticLocalSection.projective_point_field_condition.eq_zero_of_size_eq_zero _ hps.1 hK
  have h := (R.bounded_degree_map_spec (hXs K) (h_loc_4101 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end cone_polynomial_condition_2

open cone_polynomial_condition_2 in
theorem cone_polynomial_property : cone_polynomial_condition_2 := by
  intro hComp h_arg_13569 h_arg_11335 h_loc_9872 h_loc_20694 S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, h_loc_5334⟩ := hComp S (S.point_subgroup P) (h_arg_13569 S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, h_ne_zero_407⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (0 : S.G.FieldValuedPoint S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := h_arg_11335 S K P hP S₀ G₀ h_loc_5334 hG₀ o e he h_ne_zero_407
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O hlo_168 hT p hp h_loc_17970 I hI h_loc_20058
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have h_mem_1483 : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := h_loc_5334.2.1
  set h_le_391 := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.point_subgroup P)).index
  have h_ne_zero_496 : h_le_391 ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have h_measurable_43 : ∀ x, h_le_391 • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have h_loc_22687 : ∀ x ∈ S.point_subgroup P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.point_subgroup P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_loc_5334.2.2.1 h_le_391 h_ne_zero_496 s hs
    exact h_measurable_43 s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have form_nonneg_of_mem : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (valuation_subring_nat_cast_le_one_1 O n) ((inv_le_one₀ (zero_lt_iff.2 form_nonneg_of_mem)).1 hinv)
  let C : AnalyticLocalSection S O :=
    { o, e, reindex_auxiliary_polynomial := he, zero_base_change := h_ne_zero_407, integral := h_mem_1483, add := (h_loc_20694 S O hlo_168).1 o e he h_ne_zero_407 h_mem_1483 }
  let R : AnalyticSubgroupChart S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, eval_eq_coordinate := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨padic_matrix_set_transform, hK⟩ := R.exists_lipschitz_remainder hunit p hp h_loc_17970 I hI' h_loc_20058
  obtain ⟨H, H₁, -, hH₁, -⟩ := h_loc_9872 S O hlo_168
  refine ⟨n * p ^ padic_matrix_set_transform * (n₀ * h_le_391), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ h_ne_zero_496), ?_⟩
  intro u hu hcong h_loc_5363
  set w := (n₀ * h_le_391) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * h_le_391) • u = h_le_391 • n₀ • u by rw [smul_smul, Nat.mul_comm h_le_391 n₀]]
    exact h_measurable_43 _
  have hus : R.projective_point_field_condition u := AnalyticLocalSection.point_condition_of_congruent_zero C hcong
  have hws : R.projective_point_field_condition w := (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', h_loc_9963, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have h_loc_12564 : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * h_le_391) = (n₀ * h_le_391) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (h_loc_20694 S O hlo_168).2 _ m' ((hH₁ _).1 hy) (valuation_prime_and_j_constant_eq_one O hp h_loc_17970 h_loc_9963) h_loc_12564
  have h_lt_855 : ∀ τ ∈ I, S.arithmeticAction_1 τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * h_le_391) • u = h_le_391 • n₀ • u by rw [smul_smul, Nat.mul_comm h_le_391 n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (h_loc_22687 _ (h_loc_5363 τ hτ)) _
  have h := hK w a hwG hws hpa h_lt_855
  rw [show n * p ^ padic_matrix_set_transform * (n₀ * h_le_391) = (n * p ^ padic_matrix_set_transform) * (n₀ * h_le_391) from rfl, ← smul_smul]
  exact h_loc_5334.1 h

end Corollaries_1.LogCotangent_1
