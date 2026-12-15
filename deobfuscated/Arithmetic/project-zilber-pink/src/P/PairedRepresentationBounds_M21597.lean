import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

namespace PolynomialEvaluation_1

theorem bound_inf {α : Type} (a b : BoundedLatticePairs α) : matrix_list_prod_bound (a ⊓ b) = matrix_list_prod_bound a + matrix_list_prod_bound b := rfl
theorem product_bound_atom {α : Type} (a : α) : matrix_list_prod_bound (BoundedLatticePairs.atom a) = 1 := rfl
theorem box_inf_iff {α : Type} (q : α → Prop) (a b : BoundedLatticePairs α) : (a ⊓ b).box_parametrization_principle q ↔ a.box_parametrization_principle q ∧ b.box_parametrization_principle q := Iff.rfl

theorem list_product_bound_eq_sum {α : Type} (x₀ : BoundedLatticePairs α) : ∀ l : List (BoundedLatticePairs α), matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l) = matrix_list_prod_bound x₀ + (l.map matrix_list_prod_bound).sum
  | [] => by simp [BoundedLatticePairs.fold_lattice_pairs]
  | a :: l => by
    have ih := list_product_bound_eq_sum x₀ l
    simp only [BoundedLatticePairs.fold_lattice_pairs] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, matrix_list_prod_bound, ih]
    omega

theorem box_principle_fold {α : Type} {q : α → Prop} (x₀ : BoundedLatticePairs α) (h₀ : x₀.box_parametrization_principle q) :
    ∀ l : List (BoundedLatticePairs α), (∀ w ∈ l, w.box_parametrization_principle q) → (BoundedLatticePairs.fold_lattice_pairs x₀ l).box_parametrization_principle q
  | [], _ => by simpa [BoundedLatticePairs.fold_lattice_pairs] using h₀
  | a :: l, h => by
    have ih := box_principle_fold x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [BoundedLatticePairs.fold_lattice_pairs] at ih ⊢
    simp only [List.foldr_cons, BoundedLatticePairs.box_parametrization_principle]
    exact ⟨h a (by simp), ih⟩

theorem matrix_product_complexity_le {ι V : Type} (o : V) (r : WeightedFiniteSupport ι V) (c : ℕ) (h : ∀ f ∈ r.pl, matrix_list_prod_bound f.P ≤ c) :
    matrix_list_prod_bound (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (Pad_200 ι V), (∀ f ∈ L, matrix_list_prod_bound f.P ≤ c) →
      ((L.map fun f => f.P ⊓ BoundedLatticePairs.atom (SevenIndexConstraint.t o {f.ϖ} (f.g + r.θ))).map matrix_list_prod_bound).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, bound_inf, product_bound_atom]
      nlinarith
  unfold WeightedFiniteSupport.K
  rw [list_product_bound_eq_sum, product_bound_atom]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem box_parametrization_of_constraints {ι V : Type} (o : V) (r : WeightedFiniteSupport ι V) (q : SevenIndexConstraint ι V → Prop) (hc : q (SevenIndexConstraint.c r.ω r.γ))
    (mat_106 : ∀ f ∈ r.pl, f.P.box_parametrization_principle q ∧ q (SevenIndexConstraint.t o {f.ϖ} (f.g + r.θ))) : (r.K o).box_parametrization_principle q := by
  unfold WeightedFiniteSupport.K
  refine box_principle_fold (q := q) (BoundedLatticePairs.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (box_inf_iff q _ _).2 ⟨(mat_106 f hf).1, (mat_106 f hf).2⟩

section regular_level_log_bounds
variable {k s : ℕ}

private theorem growth_bound_pos (hk : 1 ≤ k) : 0 < assemble_modular_levels k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold assemble_modular_levels; positivity

theorem degree_constant_le_one (hk : 1 ≤ k) : assemble_modular_levels k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold assemble_modular_levels
  rw [div_le_one (by positivity)]
  nlinarith

private theorem growth_term_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ tot_100 k s j := by
  have he := growth_bound_pos hk
  unfold tot_100 centralizer_commute_image
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem polynomial_weight_le_one (hk : 1 ≤ k) (j : ℕ) : tot_100 k s j ≤ 1 := by
  have he0 := growth_bound_pos hk
  have he1 := degree_constant_le_one hk
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold tot_100 centralizer_commute_image
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ assemble_modular_levels k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : assemble_modular_levels k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (assemble_modular_levels k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem arithmetic_growth_nonneg (hk : 1 ≤ k) : 0 ≤ period_point_functional k s := by
  unfold period_point_functional
  exact div_nonneg (mul_nonneg (growth_term_nonneg hk 1) (growth_bound_pos hk).le) (by positivity)

theorem growth_factor_le_one (hk : 1 ≤ k) : period_point_functional k s ≤ 1 := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold period_point_functional
  rw [div_le_one (by positivity)]
  have := mul_le_mul (polynomial_weight_le_one (s := s) hk 1) (degree_constant_le_one hk) (growth_bound_pos hk).le zero_le_one
  nlinarith

theorem growth_factor_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ degree_weight_2 k s j :=
  mul_nonneg (by positivity) (arithmetic_growth_nonneg hk)

theorem growth_factor_le_linear (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : degree_weight_2 k s j ≤ 1 + 2 * k := by
  unfold degree_weight_2
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := arithmetic_growth_nonneg (s := s) hk
  have h3 := growth_factor_le_one (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - period_point_functional k s)]

theorem growth_index_le (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : real_polynomial_complexity_bound k s j G ≤ k := by
  unfold real_polynomial_complexity_bound scaled_degree_difference_correction
  have hc := polynomial_weight_le_one (s := s) hk j
  have hc' := growth_term_nonneg (s := s) hk (j - 1)
  have hθ := arithmetic_growth_nonneg (s := s) hk
  have hne_106 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_loc_16545 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hne_106 (by linarith : (0 : ℝ) ≤ 2 * tot_100 k s (j - 1) + 4 * period_point_functional k s),
    mul_le_mul_of_nonneg_left hc hne_106]

theorem growth_weight_nonneg (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ degree_weight k s j γ' := by
  unfold degree_weight
  have := mul_nonneg (growth_term_nonneg (s := s) hk j) hγ
  have := growth_factor_nonneg (s := s) hk j
  have := arithmetic_growth_nonneg (s := s) hk
  linarith

theorem growth_weight_le_quadratic (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    degree_weight k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold degree_weight
  have := mul_le_mul (polynomial_weight_le_one (s := s) hk j) hγ' hγ zero_le_one
  have := growth_factor_le_linear hk hs j
  have := growth_factor_le_one (s := s) hk
  linarith

theorem quadratic_le_constant_size (h_loc_5274 : encoding_polynomial_degree_hypothesis) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ constantSizeC_1 k := by
  have := (h_loc_5274 k s hk hs).2.2.2.2.2.1
  nlinarith

theorem weierstrass_degree_le (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end regular_level_log_bounds


section derivation_minor_term
variable {ι V : Type}
theorem atom_satisfies_affine_relations (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (SevenIndexConstraint.t z T θ : SevenIndexConstraint ι V).AffineRelationSystem R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem affine_relation_system_iff (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (SevenIndexConstraint.c ω γ : SevenIndexConstraint ι V).AffineRelationSystem R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem point_constraint_iff_mem (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (SevenIndexConstraint.t z T θ : SevenIndexConstraint ι V).GeneratedFunctionAlgebra A ↔ z ∈ A := Iff.rfl
theorem generated_function_algebra_of_weights (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (SevenIndexConstraint.c ω γ : SevenIndexConstraint ι V).GeneratedFunctionAlgebra A := trivial
end derivation_minor_term

section paired_variable_data
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def bounded_field_points (ι : Type) (s B : ℕ) : Set (analytic_ideal_condition_1 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def PairedRepresentationBounds (ι κ φ : Type) (s B k : ℕ) (a : SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s B)) : Prop :=
  a.AffineRelationSystem (constantSizeC_1 k) ∧ a.GeneratedFunctionAlgebra (bounded_field_points ι s B)

theorem base_mem_bounded_field_points (B : ℕ) : (Sum.inl () : analytic_ideal_condition_1 ι s B) ∈ bounded_field_points ι s B := by simp [bounded_field_points]
theorem field_point_mem_bounded_set (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : analytic_ideal_condition_1 ι s B) ∈ bounded_field_points ι s B := by simp [bounded_field_points]

theorem terminal_index_mem (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : CompatibleLevelOperators ι κ φ s) ∈ valuation_test_family κ i := by
  simp [valuation_test_family]
theorem prime_compatibility_mem : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : CompatibleLevelOperators ι κ φ s) ∈ compatible_level_operator_set κ := by
  simp [compatible_level_operator_set]

theorem paired_weight_le_one_sub_inv_size (hR : 3 ≤ constantSizeC_1 k) (x : PairedCoordinateIndices ι φ s k) (l : ι) :
    2 / (constantSizeC_1 k : ℝ) ≤ (paired_coordinate_weight x l : ℝ) ∧ (paired_coordinate_weight x l : ℝ) ≤ 1 - 1 / (constantSizeC_1 k : ℝ) := by
  have wed_100 : (x.1 l : ℕ) < constantSizeC_1 k := (x.1 l).isLt
  have par_101 : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ constantSizeC_1 k := by
    have : max 2 (x.1 l : ℕ) ≤ constantSizeC_1 k - 1 := max_le (by omega) (by omega)
    omega
  have e : (paired_coordinate_weight x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (constantSizeC_1 k : ℝ) := by
    rw [paired_coordinate_weight, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hlo_118 : (0 : ℝ) < constantSizeC_1 k := by exact_mod_cast (show 0 < constantSizeC_1 k by omega)
  have h_loc_23909 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast par_101
  have h_loc_16964 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ constantSizeC_1 k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right h_loc_23909 hlo_118.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hlo_118]
  exact h_loc_16964

theorem paired_weights_eq_or_level_eq_one (x : PairedCoordinateIndices ι φ s k) (l : CompatibleLevelOperators ι κ φ s) : (∃ l', level_operator_weight x l = paired_coordinate_weight x l') ∨ level_operator_weight x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem level_operator_weight_bounds (hR : 3 ≤ constantSizeC_1 k) (x : PairedCoordinateIndices ι φ s k) (l : CompatibleLevelOperators ι κ φ s) :
    2 / (constantSizeC_1 k : ℝ) ≤ (level_operator_weight x l : ℝ) ∧ (level_operator_weight x l : ℝ) ≤ 1 := by
  have hlo_118 : (0 : ℝ) < constantSizeC_1 k := by exact_mod_cast (show 0 < constantSizeC_1 k by omega)
  have h_loc_21996 : (3 : ℝ) ≤ constantSizeC_1 k := by exact_mod_cast hR
  rcases paired_weights_eq_or_level_eq_one x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := paired_weight_le_one_sub_inv_size hR x l'
    have hp : 0 ≤ 1 / (constantSizeC_1 k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hlo_118]; linarith, le_rfl⟩

private theorem level_operator_weight_le_one (hR : 3 ≤ constantSizeC_1 k) (x : PairedCoordinateIndices ι φ s k) (l : CompatibleLevelOperators ι κ φ s) : level_operator_weight x l ≤ 1 := by
  have := (level_operator_weight_bounds hR x l).2
  exact_mod_cast this

theorem lifted_coordinate_nonneg_le_sq (hk : 1 ≤ k) (x : PairedCoordinateIndices ι φ s k) (i : Fin s) : 0 ≤ lift_subspace_1 x i ∧ lift_subspace_1 x i ≤ (k : ℝ) ^ 2 := by
  have hlo_118 : (0 : ℝ) < constantSizeC_1 k := by exact_mod_cast (show 0 < constantSizeC_1 k from Nat.one_le_two_pow)
  have wed_100 : (x.2.1 i : ℕ) ≤ k * k * constantSizeC_1 k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have h_loc_306 : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * constantSizeC_1 k := by
    rw [sq]; exact_mod_cast wed_100
  unfold lift_subspace_1
  exact ⟨by positivity, by rw [div_le_iff₀ hlo_118]; exact h_loc_306⟩


theorem polynomial_parameter_card (i : Fin s) :
    matrix_list_prod_bound (map_111 κ n i : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))) = 1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))),
      (∀ b, matrix_list_prod_bound (f b) = 1) → ((L.map f).map matrix_list_prod_bound).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold map_111
  rw [list_product_bound_eq_sum, product_bound_atom, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem lift_polynomial_eq_inf (x : PairedCoordinateIndices ι φ s k) (i : Fin s) (P : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))))
    {f : Pad_200 (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))} (hf : f ∈ (paired_coordinate_data κ n x i P).pl) :
    f.P = P ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = real_polynomial_complexity_bound k s j (x.2.2.1 i f') := by
  simp only [paired_coordinate_data, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem polynomial_list_length_le (hφ : Fintype.card φ ≤ k) (x : PairedCoordinateIndices ι φ s k) (i : Fin s)
    (P : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))) : (paired_coordinate_data κ n x i P).pl.length ≤ k := by
  simp only [paired_coordinate_data, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem matrix_list_complexity_le (hφ : Fintype.card φ ≤ k) (x : PairedCoordinateIndices ι φ s k) (i : Fin s)
    (P : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))) :
    matrix_list_prod_bound ((paired_coordinate_data κ n x i P).K (.inl ())) ≤ 1 + k * (matrix_list_prod_bound P + (1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := matrix_product_complexity_le (Sum.inl ()) (paired_coordinate_data κ n x i P) (matrix_list_prod_bound P + (1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(lift_polynomial_eq_inf x i P hf).1, bound_inf, bound_inf, polynomial_parameter_card]; exact le_rfl)
  have hl := polynomial_list_length_le (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem iterated_lattice_inf_succ (x : PairedCoordinateIndices ι φ s k) (j : ℕ) : iterated_lattice_inf κ n x (j + 1) =
    if h : j < s then iterated_lattice_inf κ n x j ⊓ coordinate_lattice_pair κ n x ⟨j, h⟩ else iterated_lattice_inf κ n x j := rfl

theorem iterated_inf_size_le (hφ : Fintype.card φ ≤ k) (x : PairedCoordinateIndices ι φ s k) : ∀ j : ℕ,
    matrix_list_prod_bound (iterated_lattice_inf κ n x j) + (1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := iterated_inf_size_le hφ x j
    rw [iterated_lattice_inf_succ]
    split_ifs with h
    · rw [bound_inf]
      have hK : matrix_list_prod_bound (coordinate_lattice_pair κ n x ⟨j, h⟩) ≤
          1 + k * (matrix_list_prod_bound (iterated_lattice_inf κ n x j) + (1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 2) :=
        matrix_list_complexity_le hφ x ⟨j, h⟩ (iterated_lattice_inf κ n x j)
      calc matrix_list_prod_bound (iterated_lattice_inf κ n x j) + matrix_list_prod_bound (coordinate_lattice_pair κ n x ⟨j, h⟩) + (1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (matrix_list_prod_bound (iterated_lattice_inf κ n x j) + (1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 3) := weierstrass_degree_le _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem partial_sum_range_formula (x : PairedCoordinateIndices ι φ s k) : ∀ j : ℕ, matrix_list_prod_bound (iterated_lattice_inf κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then matrix_list_prod_bound (coordinate_lattice_pair κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, iterated_lattice_inf_succ]
    split_ifs with h
    · rw [bound_inf, partial_sum_range_formula x j]; omega
    · rw [partial_sum_range_formula x j]; omega

theorem auxiliary_index_card_le (h_loc_5274 : encoding_polynomial_degree_hypothesis) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : PairedCoordinateIndices ι φ s k) : ((List.finRange s).map fun i => matrix_list_prod_bound (coordinate_lattice_pair κ n x i)).sum ≤ constantSizeC_1 k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, matrix_list_prod_bound (coordinate_lattice_pair κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then matrix_list_prod_bound (coordinate_lattice_pair κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then matrix_list_prod_bound (coordinate_lattice_pair κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := partial_sum_range_formula (κ := κ) (n := n) x s
  have h3 := iterated_inf_size_le (κ := κ) (n := n) hφ x s
  have hB := ((h_loc_5274 k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (derivation_pairing ι n s k + 1) ^ Fintype.card ι ≤ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold derivation_pairing; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have abv_100 : (k + 2) ^ s * ((1 + (derivation_pairing ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((chart_repr_eventually_eq_comp (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section g_of_lefschetz_and_symmetric_operators
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC_1 k) (h_loc_21996 : 3 ≤ constantSizeC_1 k)
include hk hR

theorem paired_box_parametrization : (level_operator_lattice_pairs κ n : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))).box_parametrization_principle (PairedRepresentationBounds ι κ φ s (derivation_pairing ι n s k) k) :=
  ⟨(atom_satisfies_affine_relations _ _ _ _).2 ⟨⟨_, prime_compatibility_mem⟩, arithmetic_growth_nonneg hk, by nlinarith [growth_factor_le_one (s := s) hk]⟩, base_mem_bounded_field_points _⟩

theorem paired_representation_bound (i : Fin s) :
    (map_111 κ n i : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))).box_parametrization_principle (PairedRepresentationBounds ι κ φ s (derivation_pairing ι n s k) k) := by
  have h0 := arithmetic_growth_nonneg (s := s) hk
  have h1 := growth_factor_le_one (s := s) hk
  unfold map_111
  refine box_principle_fold (q := PairedRepresentationBounds ι κ φ s (derivation_pairing ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atom_satisfies_affine_relations _ _ _ _).2 ⟨⟨_, terminal_index_mem i⟩, by linarith, by nlinarith⟩, field_point_mem_bounded_set _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atom_satisfies_affine_relations _ _ _ _).2 ⟨⟨_, terminal_index_mem i⟩, by linarith, by nlinarith⟩, field_point_mem_bounded_set _ i _⟩

include hs h_loc_21996 in
theorem coordinate_box_parametrization (x : PairedCoordinateIndices ι φ s k) (i : Fin s) (P : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))))
    (hP : P.box_parametrization_principle (PairedRepresentationBounds ι κ φ s (derivation_pairing ι n s k) k)) :
    ((paired_coordinate_data κ n x i P).K (.inl ())).box_parametrization_principle (PairedRepresentationBounds ι κ φ s (derivation_pairing ι n s k) k) := by
  have h0 := arithmetic_growth_nonneg (s := s) hk
  have h1 := growth_factor_le_one (s := s) hk
  have hg := lifted_coordinate_nonneg_le_sq hk x i
  apply box_parametrization_of_constraints
  · refine ⟨(affine_relation_system_iff _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, generated_function_algebra_of_weights _ _ _⟩
    · show paired_coordinate_weight_1 κ x i l ≤ 1
      unfold paired_coordinate_weight_1
      split_ifs
      exacts [level_operator_weight_le_one h_loc_21996 x l, zero_le_one]
    · show 1 / 2 ≤ paired_coordinate_weight_1 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold paired_coordinate_weight_1
      rw [if_pos (terminal_index_mem i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact growth_weight_nonneg hk _ hg.1
    · exact (growth_weight_le_quadratic hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := lift_polynomial_eq_inf x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, paired_representation_bound hk hR i⟩, paired_box_parametrization hk hR⟩
    · have hG := growth_index_le (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atom_satisfies_affine_relations _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, base_mem_bounded_field_points _⟩
      · show 0 ≤ f.g + period_point_functional k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + period_point_functional k s ≤ _
        rw [hgf]
        nlinarith

include hs h_loc_21996 in
theorem iterated_lattice_inf_box_parametrization (x : PairedCoordinateIndices ι φ s k) : ∀ j : ℕ, (iterated_lattice_inf κ n x j).box_parametrization_principle (PairedRepresentationBounds ι κ φ s (derivation_pairing ι n s k) k)
  | 0 => paired_box_parametrization hk hR
  | j + 1 => by
    rw [iterated_lattice_inf_succ]
    split_ifs with h
    · exact (box_inf_iff _ _ _).2 ⟨iterated_lattice_inf_box_parametrization x j, coordinate_box_parametrization hk hs hR h_loc_21996 x ⟨j, h⟩ _ (iterated_lattice_inf_box_parametrization x j)⟩
    · exact iterated_lattice_inf_box_parametrization x j
end g_of_lefschetz_and_symmetric_operators

end paired_variable_data

end PolynomialEvaluation_1

theorem finite_type_condition_of_log_bound (h_loc_5274 : encoding_polynomial_degree_hypothesis) : polynomial_reduction_condition_37 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (h_loc_5274 k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ constantSizeC_1 k := by nlinarith
  have h_loc_21996 : 3 ≤ constantSizeC_1 k := by nlinarith
  have h_loc_15205 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC_1 k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ constantSizeC_1 k by omega), (show 0 < constantSizeC_1 k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (CompatibleLevelOperators ι κ φ s) ≤ constantSizeC_1 k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < summand_degree ι κ φ n s l ∧ summand_degree ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((constantSizeC_1 k : ℕ) : ℝ) ≤ (level_operator_weight x l : ℝ) ∧ (level_operator_weight x l : ℝ) ≤ 2 - 1 / ((constantSizeC_1 k : ℕ) : ℝ)
    have h := PolynomialEvaluation_1.level_operator_weight_bounds h_loc_21996 x l
    have hlo_118 : (1 : ℝ) ≤ constantSizeC_1 k := by exact_mod_cast (show 1 ≤ constantSizeC_1 k by omega)
    have : 1 / ((constantSizeC_1 k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hlo_118
    exact ⟨h.1, by linarith [h.2]⟩
  · exact PolynomialEvaluation_1.base_mem_bounded_field_points _
  · show (((List.finRange s).map fun i => paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)).map
      fun r => matrix_list_prod_bound (r.K (Sum.inl ()))).sum ≤ constantSizeC_1 k
    rw [List.map_map]
    exact PolynomialEvaluation_1.auxiliary_index_card_le h_loc_5274 hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, PolynomialEvaluation_1.coordinate_box_parametrization hk hs h_loc_15205 h_loc_21996 x i _ (PolynomialEvaluation_1.iterated_lattice_inf_box_parametrization hk hs h_loc_15205 h_loc_21996 x i), ?_⟩
    · show SevenIndexConstraint.AffineRelationSystem (constantSizeC_1 k) (SevenIndexConstraint.t (Sum.inr (Sum.inl i) : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)) (valuation_test_family κ i) (period_point_functional k s))
      exact (PolynomialEvaluation_1.atom_satisfies_affine_relations _ _ _ _).2 ⟨⟨_, PolynomialEvaluation_1.terminal_index_mem i⟩, PolynomialEvaluation_1.arithmetic_growth_nonneg hk,
        by nlinarith [PolynomialEvaluation_1.growth_factor_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := PolynomialEvaluation_1.lift_polynomial_eq_inf x i _ hf
      refine ⟨?_, ?_⟩
      · show summand_degree ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end w_arith.ConstantTuple_1
