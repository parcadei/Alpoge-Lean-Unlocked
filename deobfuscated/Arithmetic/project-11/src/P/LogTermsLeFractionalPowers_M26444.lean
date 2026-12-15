module

public import P.ExistsExponentialCountingParameters_M37345

@[expose] public section

namespace Ari_102.PolynomialEliminationData.ModularCombinatorics
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section

def root_weight_of_positive_form (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def exists_bounded_projection_code (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma reconstruct_projection_pair (s : SignType) : root_weight_of_positive_form (exists_bounded_projection_code s 0) (exists_bounded_projection_code s 1) = s := by cases s <;> simp [root_weight_of_positive_form, exists_bounded_projection_code]

section h_arg_10242
variable {J FiniteComparisonData Q N : Type}

structure RoleCoverage (role : Q × N → J ⊕ FiniteComparisonData) : Prop where
  exists_group_factorization : ∀ j, ∃ p, role p = .inl j
  exists_integral_matrix_of_real_roots : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_role_coverage [Fintype J] [Fintype FiniteComparisonData] [Fintype Q] [Fintype N] [Nonempty FiniteComparisonData] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card FiniteComparisonData + n ≤ card N) : ∃ role : Q × N → J ⊕ FiniteComparisonData, RoleCoverage role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (FiniteComparisonData ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty FiniteComparisonData›
  let slice_intersection_dimension_bound : Q × Fin n → J ⊕ FiniteComparisonData := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ FiniteComparisonData := Function.extend f (Sum.elim .inr fun a => slice_intersection_dimension_bound (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, slice_intersection_dimension_bound, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {PrimeAdicLiftingHypotheses Kv : Type} {role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)}

def eval_tagged_role (role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)) (tb : (PrimeAdicLiftingHypotheses → F) → Kv → F) (tag : J → PrimeAdicLiftingHypotheses → F) (val : J → Kv → F)
    (p : Q × N × (PrimeAdicLiftingHypotheses ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_tagged_role [Fintype J] [Fintype Q] (h : RoleCoverage role) (tb : (PrimeAdicLiftingHypotheses → F) → Kv → F) (tag : J → PrimeAdicLiftingHypotheses → F)
    (val : J → Kv → F) : ∏ q, Deduction_1 (fun p => eval_tagged_role role tb tag val (q, p)) = ∏ j, algebraic_independent_of_adjoin_eq_top (val j = tb (tag j)) := by
  simp only [Deduction_1, prod_indicator_eq_indicator_forall]
  refine indicator_congr ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.exists_group_factorization j
    obtain ⟨b, hb⟩ := h.exists_integral_matrix_of_real_roots q (tag j)
    funext k
    simpa [eval_tagged_role, ha, hb] using H q a b (fun k => by simp [eval_tagged_role, ha, hb]) k
  · have key : ∀ a, eval_tagged_role role tb tag val (q, a, .inr k) = tb (fun k => eval_tagged_role role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [eval_tagged_role]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma extend_role_coordinate_dependence {ι : Type} [Nonempty ι] (tb : (PrimeAdicLiftingHypotheses → F) → Kv → F) {tag : (ι → F) → J → PrimeAdicLiftingHypotheses → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, depends_on_one_coordinate (tag · j k)) (h2 : ∀ j k, depends_on_one_coordinate (val · j k)) (p : Q × N × (PrimeAdicLiftingHypotheses ⊕ Kv)) :
    depends_on_one_coordinate fun x => eval_tagged_role role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [eval_tagged_role]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact depends_on_one_coordinate.const _
end h_arg_10242

section operator_family_lipschitz_bound
variable {J differential_family_bound PrimeAdicLiftingHypotheses : Type} [Fintype J] {i d : ℕ}

abbrev AnalyticAlgebraicHypotheses (J : Type) (i d : ℕ) := Unit ⊕ J × (Equ_100 i d ⊕ Fin 2)

def exists_integral_eigenvalue_bound (u : Equ_100 i d ⊕ Fin 2 → F) : DifferentialHeightData := witt_linear_map (fun a => u (.inl a)) * (root_weight_of_positive_form (u (.inr 0)) (u (.inr 1)) : DifferentialHeightData)

def operator_family_lipschitz_bound (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (y (.inr (.inl ())) = 0) * ∏ j, exists_integral_eigenvalue_bound fun a => y (.inr (.inr (j, a)))

lemma operator_bound_family [V : Val] (hV : ∀ j ≤ i, V.BaseChangeCompatibility j (log_deriv_sum_eq_zero_of_prod_eq_one d)) :
    joint_weight_filtration (1 + card J * ((i + 1) * 1 + 1)) (operator_family_lipschitz_bound (J := J) (differential_family_bound := differential_family_bound) (i := i) (d := d)) := by
  have wed_100 : ∀ a : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d, depends_on_one_coordinate fun y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F => y a := depends_on_one_coordinate.exists_complex_lattice_realization
  refine (joint_weight_filtration.tendsto_of_flat_valuation_transfer (wed_100 (.inr (.inl ()))) (wed_100 (.inr (.inl ()))) (wed_100 (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (joint_weight_filtration_prod fun j => joint_weight_filtration.mul ?_ ?_)
  · exact growth_le_of_power_bound (joint_weight_filtration_prod fun l : Fin (i + 1) => joint_weight_filtration.exists_integral_matrix_of_real_roots (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => wed_100 (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact joint_weight_filtration.val (wed_100 (.inr (.inr (j, .inr 0)))) (wed_100 (.inr (.inr (j, .inr 1)))) (wed_100 (.inr (.inl ())))
      fun a b _ => (root_weight_of_positive_form a b : DifferentialHeightData)

lemma local_test_bound_eigenvalue {D : ℕ} (hD : 2 ^ d ≤ D) (u : Equ_100 i d ⊕ Fin 2 → F) : isi_100 D (exists_integral_eigenvalue_bound u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := nonarchimedean_matrix_mul_bound
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (witt_linear_map_degree_bound hD _) (is_admissible_scalar.coe _).exists_uniform_weight_power_bound (matrix_norm_nonneg _ _) (by positivity)
    _ = _ := mul_one _

lemma operator_family_degree_bound {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) :
    isi_100 D (operator_family_lipschitz_bound y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := nonarchimedean_matrix_mul_bound
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (integral_bound_le_one _) ((size_prod_le _ _).trans
        (prod_le_prod₀ (fun _ _ => matrix_norm_nonneg _ _) fun _ _ => local_test_bound_eigenvalue hD _)) (matrix_norm_nonneg _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma operator_family_support_projector (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) : LieSupportProjector 0 (i + 1) (operator_family_lipschitz_bound y) :=
  (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun _ _ => (witt_linear_map_support _).mul (is_admissible_scalar.coe _).f670928)

def extend_assignment (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) (j : J) : PrimeAdicLiftingHypotheses → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def exists_bounded_power_expansion (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType) (t : PrimeAdicLiftingHypotheses → F) : Fin 2 → F :=
  exists_bounded_projection_code (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma extend_assignment_depends_on_coordinate (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (j : J) (k : PrimeAdicLiftingHypotheses) : depends_on_one_coordinate (extend_assignment e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [extend_assignment, e.injective.extend_apply]
    cases a <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _
  · simp only [extend_assignment, Function.extend_apply' _ _ _ h]
    exact depends_on_one_coordinate.const _

omit [Fintype J] in
lemma projection_code_extend_assignment (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType)
    (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) (j : J) :
    exists_bounded_power_expansion e β (extend_assignment e y j) = exists_bounded_projection_code (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [exists_bounded_power_expansion, extend_assignment, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma sum_projection_codes_eq_witt_sum (β : (Equ_100 i d → F) → SignType) :
    ∑ u : Equ_100 i d ⊕ Fin 2 → F, exists_integral_eigenvalue_bound u * algebraic_independent_of_adjoin_eq_top ((fun k => u (.inr k)) = exists_bounded_projection_code (β fun a => u (.inl a))) =
      ∑ φ, witt_linear_map φ * (β φ : DifferentialHeightData) := by
  rw [sum_pi_sum_type_mul]
  refine sum_congr rfl fun φ _ => ?_
  simp only [exists_integral_eigenvalue_bound, Sum.elim_inl, Sum.elim_inr, mul_comm _ (algebraic_independent_of_adjoin_eq_top _)]
  rw [sum_indicator_eq_mul (exists_bounded_projection_code (β φ)) fun v => witt_linear_map φ * (root_weight_of_positive_form (v 0) (v 1) : DifferentialHeightData), reconstruct_projection_pair]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)}

def encode_role_coordinates (role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)) (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType)
    (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) : Q × N × (PrimeAdicLiftingHypotheses ⊕ Fin 2) → F :=
  eval_tagged_role role (exists_bounded_power_expansion e β) (extend_assignment e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma role_encoding_product_formula (h : RoleCoverage role) (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType) (x : J × differential_family_bound → F) :
    ∑ u : AnalyticAlgebraicHypotheses J i d → F, operator_family_lipschitz_bound (Sum.elim x u) * ∏ q, Deduction_1 (fun p => encode_role_coordinates role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, witt_linear_map φ * (β (fun k => x (j, k)) φ : DifferentialHeightData) := by
  simp only [encode_role_coordinates, prod_tagged_role h, projection_code_extend_assignment, operator_family_lipschitz_bound, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sum_projection_codes_eq_witt_sum]
  rw [sum_pi_sum_type_mul, ← sum_pi_prod_eq_prod_sum, ← sum_curry_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_indicator_eq_indicator (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, indicator_true, one_mul]
end operator_family_lipschitz_bound

lemma local_test_bound_prod {T D n : ℕ} {f : modular_matrix_space T → DifferentialHeightData} (h : ∀ g, isi_100 D (f g) ≤ 2 ^ n) : isi_100 D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := size_prod_le _ _
    _ ≤ ∏ _g : modular_matrix_space T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => matrix_norm_nonneg _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma log_terms_le_fractional_powers {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {DifferentialGeneratingSystem : Frame} {T i c h D₁ m d k W : ℕ} {J differential_family_bound : Type} [Fintype J] [Fintype differential_family_bound]
    {E : (differential_family_bound → F) → DifferentialHeightData} (hE : ∀ x, isi_100 D₁ (E x) ≤ 2 ^ m ∧ LieSupportProjector 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ DifferentialGeneratingSystem.D) (hV : ∀ j ≤ i, V.BaseChangeCompatibility j (log_deriv_sum_eq_zero_of_prod_eq_one d)) (h3 : card differential_family_bound + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : DifferentialGeneratingSystem.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + DifferentialGeneratingSystem.s ≤ h) :
    FermionicVacuumRelations DifferentialGeneratingSystem i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (indexed_height_data (T := T) (J := J) E)
      (differential_height_of_family (Q := Fin W) (J := Fin (2 ^ (2 * k))) (PrimeAdicLiftingHypotheses := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => witt_sum_height_comparison h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (differential_family_bound ⊕ Equ_100 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := log_terms_le_fractional_powers (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exists_role_coverage (J := J) (FiniteComparisonData := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card differential_family_bound)]
  have hA : card (AnalyticAlgebraicHypotheses J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : modular_matrix_space T → (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F, isi_100 DifferentialGeneratingSystem.D (∏ g, operator_family_lipschitz_bound (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => local_test_bound_prod fun g => (operator_family_degree_bound h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : modular_matrix_space T → (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F, LieSupportProjector 0 (i + 1) (∏ g, operator_family_lipschitz_bound (x g)) :=
    fun x => LieSupportProjector.witt_filtration_finset_prod fun g _ => operator_family_support_projector _
  have hs : ∀ x : modular_matrix_space T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, is_admissible_scalar (differential_height_of_family x) :=
    fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  refine ⟨AnalyticAlgebraicHypotheses J i d, inferInstance, fun x => ∏ g, operator_family_lipschitz_bound (x g), encode_role_coordinates role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    extend_role_coordinate_dependence _ (extend_assignment_depends_on_coordinate e) fun j t => depends_on_one_coordinate.exists_complex_lattice_realization _, fun h' => ?_⟩
  · refine (differential_height_family_condition.exists_column_choice_for_det_product (operator_bound_family hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine frame_kernel_comparison.flat_step_of_bounded_projectors (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => LieSupportProjector.pol_100 fun u _ => (he _).mul (hs _).f670928) (fun z _ _ => ?_) hc
  · simp only [differential_height_of_family, ← prod_mul_distrib]
    rw [sum_pi_prod_eq_prod_sum fun g u => operator_family_lipschitz_bound (Sum.elim (z g) u) * ∏ q, Deduction_1 fun p => encode_role_coordinates role e β (Sum.elim (z g) u) (q, p)]
    simp only [role_encoding_product_formula hr]
    exact height_data_comparison.witt_filtration_finset_prod fun g _ => height_data_comparison.witt_filtration_finset_prod fun j _ => hβ _
  · have hu : (card (modular_matrix_space T → AnalyticAlgebraicHypotheses J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (modular_matrix_space T → AnalyticAlgebraicHypotheses J i d → F) = 2 ^ (card (AnalyticAlgebraicHypotheses J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := differential_height_data_sum_le _ _
      _ ≤ ∑ _u : modular_matrix_space T → AnalyticAlgebraicHypotheses J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          nonarchimedean_matrix_mul_bound.trans (mul_le_mul (hn _) (hs _).exists_uniform_weight_power_bound (matrix_norm_nonneg _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end Ari_102.PolynomialEliminationData.ModularCombinatorics
