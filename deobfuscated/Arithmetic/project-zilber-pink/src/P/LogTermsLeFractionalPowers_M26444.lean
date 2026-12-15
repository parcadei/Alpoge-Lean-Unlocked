module
public import P.ExistsExponentialCountingParameters_M37345
public import P.ExistsNonzeroGeneratorsWithOne_M76981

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

lemma reconstruct_projection_pair (s : SignType) : root_weight_of_positive_form (exists_bounded_projection_code s 0) (exists_bounded_projection_code s 1) = s := by
  cases s <;> simp [root_weight_of_positive_form, exists_bounded_projection_code]

section h_arg_10242
variable {J FiniteComparisonData Q N : Type}

structure RoleCoverage (role : Q × N → J ⊕ FiniteComparisonData) : Prop where
  exists_group_factorization : ∀ j, ∃ p, role p = .inl j
  exists_integral_matrix_of_real_roots : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_role_coverage [Fintype J] [Fintype FiniteComparisonData] [Fintype Q] [Fintype N] [Nonempty FiniteComparisonData] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card FiniteComparisonData + n ≤ card N) : ∃ role : Q × N → J ⊕ FiniteComparisonData, RoleCoverage role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (FiniteComparisonData ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty FiniteComparisonData›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {PrimeAdicLiftingHypotheses Kv : Type} {role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)}

def eval_tagged_role (role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)) (tb : (PrimeAdicLiftingHypotheses → F) → Kv → F) (tag : J → PrimeAdicLiftingHypotheses → F) (val : J → Kv → F)
    (p : Q × N × (PrimeAdicLiftingHypotheses ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_tagged_role [Fintype J] [Fintype Q] (h : RoleCoverage role) (tb : (PrimeAdicLiftingHypotheses → F) → Kv → F) (tag : J → PrimeAdicLiftingHypotheses → F)
    (val : J → Kv → F) : ∏ q, Deduction_1 (fun p => eval_tagged_role role tb tag val (q, p)) = ∏ j, algebraic_independent_of_adjoin_eq_top (val j = tb (tag j)) := by
  simp only [Deduction_1, prod_indicator_eq_indicator_forall]
  refine indicator_congr ⟨fun hc j => ?_, fun wed_100 q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.exists_group_factorization j
    obtain ⟨n', hn'⟩ := h.exists_integral_matrix_of_real_roots q (tag j)
    exact funext (by simpa [eval_tagged_role, hn, hn'] using hc q n n' (fun k => by simp [eval_tagged_role, hn, hn']))
  · have key : ∀ m, (fun k => eval_tagged_role role tb tag val (q, m, .inr k)) =
        tb fun k => eval_tagged_role role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [eval_tagged_role, hr, wed_100]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma extend_role_coordinate_dependence {ι : Type} [Nonempty ι] (tb : (PrimeAdicLiftingHypotheses → F) → Kv → F) {tag : (ι → F) → J → PrimeAdicLiftingHypotheses → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, depends_on_one_coordinate (tag · j k)) (h2 : ∀ j k, depends_on_one_coordinate (val · j k)) (p : Q × N × (PrimeAdicLiftingHypotheses ⊕ Kv)) :
    depends_on_one_coordinate fun x => eval_tagged_role role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [eval_tagged_role]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact depends_on_one_coordinate.const _
  · exact depends_on_one_coordinate.const _
end h_arg_10242

section operator_family_lipschitz_bound
variable {J differential_family_bound PrimeAdicLiftingHypotheses : Type} [Fintype J] {i d : ℕ}

abbrev AnalyticAlgebraicHypotheses (J : Type) (i d : ℕ) := Unit ⊕ J × (Equ_100 i d ⊕ Fin 2)

def exists_integral_eigenvalue_bound (u : Equ_100 i d ⊕ Fin 2 → F) : DifferentialHeightData := witt_linear_map (fun a => u (.inl a)) * (root_weight_of_positive_form (u (.inr 0)) (u (.inr 1)) : DifferentialHeightData)

def operator_family_lipschitz_bound (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (y (.inr (.inl ())) = 0) * ∏ j, exists_integral_eigenvalue_bound fun a => y (.inr (.inr (j, a)))

lemma operator_bound_family [V : Val] (hV : ∀ j ≤ i, V.BaseChangeCompatibility j (log_deriv_sum_eq_zero_of_prod_eq_one d)) :
    joint_weight_filtration (1 + card J * ((i + 1) * 1 + 1)) (operator_family_lipschitz_bound (J := J) (differential_family_bound := differential_family_bound) (i := i) (d := d)) := by
  have : Nonempty ((J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, joint_weight_filtration ((i + 1) * 1 + 1) fun y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F =>
      exists_integral_eigenvalue_bound fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := joint_weight_filtration_prod (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      joint_weight_filtration.exists_integral_matrix_of_real_roots (ι := (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
    have h2 := joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization (ι := (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) (.inr (.inr (j, .inr 0))))
      (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (j, .inr 1)))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (j, .inr 1)))) fun a b _ => (root_weight_of_positive_form a b : DifferentialHeightData)
    rw [Fintype.card_fin] at h1
    exact (joint_weight_filtration.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := joint_weight_filtration.tendsto_of_flat_valuation_transfer (depends_on_one_coordinate.exists_complex_lattice_realization (ι := (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) (.inr (.inl ()))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl ())))
    (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl ()))) fun a _ _ => a = 0
  exact (joint_weight_filtration.mul h0 (joint_weight_filtration_prod hw)).mono le_rfl fun y => rfl

lemma operator_family_degree_bound {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) :
    isi_100 D (operator_family_lipschitz_bound y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact is_polynomial_degree_bound.height_mul_le_pow_add (is_polynomial_degree_bound.admissible_scalar_height_bound (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
    (is_polynomial_degree_bound.product_bound_le_pow_card_mul fun j => is_polynomial_degree_bound.admissible_product_le_pow (witt_linear_map_degree_bound hD _) (is_admissible_scalar.coe _))

lemma operator_family_support_projector (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) : LieSupportProjector 0 (i + 1) (operator_family_lipschitz_bound y) := by
  exact (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => (witt_linear_map_support _).mul (is_admissible_scalar.coe _).f670928)

def extend_assignment (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) (j : J) : PrimeAdicLiftingHypotheses → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def exists_bounded_power_expansion (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType) (t : PrimeAdicLiftingHypotheses → F) : Fin 2 → F :=
  exists_bounded_projection_code (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma extend_assignment_depends_on_coordinate (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (j : J) (k : PrimeAdicLiftingHypotheses) : depends_on_one_coordinate (extend_assignment e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [extend_assignment, e.injective.extend_apply]
    rcases w with w | a
    · exact depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (j, w))
    · exact depends_on_one_coordinate.exists_complex_lattice_realization (ι := (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) := ⟨.inr (.inl ())⟩
    simp only [extend_assignment, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact depends_on_one_coordinate.const 0

omit [Fintype J] in
lemma projection_code_extend_assignment (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType)
    (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) (j : J) :
    exists_bounded_power_expansion e β (extend_assignment e y j) = exists_bounded_projection_code (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [exists_bounded_power_expansion, extend_assignment, e.injective.extend_apply]

lemma sum_projection_codes_eq_witt_sum (β : (Equ_100 i d → F) → SignType) :
    ∑ u : Equ_100 i d ⊕ Fin 2 → F, exists_integral_eigenvalue_bound u * algebraic_independent_of_adjoin_eq_top ((fun k => u (.inr k)) = exists_bounded_projection_code (β fun a => u (.inl a))) =
      ∑ φ, witt_linear_map φ * (β φ : DifferentialHeightData) := by
  rw [sum_pi_sum_type_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [exists_integral_eigenvalue_bound, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sum_indicator_eq_mul, reconstruct_projection_pair]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)}

def encode_role_coordinates (role : Q × N → J ⊕ (PrimeAdicLiftingHypotheses → F)) (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType)
    (y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F) : Q × N × (PrimeAdicLiftingHypotheses ⊕ Fin 2) → F :=
  eval_tagged_role role (exists_bounded_power_expansion e β) (extend_assignment e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma role_encoding_product_formula (h : RoleCoverage role) (e : differential_family_bound ⊕ Equ_100 i d ↪ PrimeAdicLiftingHypotheses) (β : (differential_family_bound → F) → (Equ_100 i d → F) → SignType) (x : J × differential_family_bound → F) :
    ∑ u : AnalyticAlgebraicHypotheses J i d → F, operator_family_lipschitz_bound (Sum.elim x u) * ∏ q, Deduction_1 (fun p => encode_role_coordinates role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, witt_linear_map φ * (β (fun k => x (j, k)) φ : DifferentialHeightData) := by
  have hc : ∀ y : (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F, ∏ q, Deduction_1 (fun p => encode_role_coordinates role e β y (q, p)) =
      ∏ j, algebraic_independent_of_adjoin_eq_top ((fun k => y (.inr (.inr (j, .inr k)))) =
        exists_bounded_projection_code (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [encode_role_coordinates]
    rw [prod_tagged_role h]
    simp only [projection_code_extend_assignment]
  let G : J → (Equ_100 i d ⊕ Fin 2 → F) → DifferentialHeightData := fun j v =>
    exists_integral_eigenvalue_bound v * algebraic_independent_of_adjoin_eq_top ((fun k => v (.inr k)) = exists_bounded_projection_code (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (Equ_100 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, witt_linear_map φ * (β (fun k => x (j, k)) φ : DifferentialHeightData) := by
    rw [sum_curry_eq_sum (f := fun w => ∏ j, G j (w j)), sum_pi_prod_eq_prod_sum]
    exact Finset.prod_congr rfl fun j _ => sum_projection_codes_eq_witt_sum _
  have hs : ∑ s : Unit → F, (algebraic_independent_of_adjoin_eq_top (s () = 0) : DifferentialHeightData) = 1 := by
    rw [sum_indicator_eq_indicator (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      indicator_true]
  rw [sum_pi_sum_type_mul (U := Unit) (U' := J × (Equ_100 i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (algebraic_independent_of_adjoin_eq_top (s () = 0) : DifferentialHeightData) *
        ∑ w : J × (Equ_100 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [operator_family_lipschitz_bound, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end operator_family_lipschitz_bound

lemma log_terms_le_fractional_powers {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {DifferentialGeneratingSystem : Frame} {T i c h D₁ m d k W : ℕ} {J differential_family_bound : Type} [Fintype J] [Fintype differential_family_bound]
    {E : (differential_family_bound → F) → DifferentialHeightData} (hE : ∀ x, isi_100 D₁ (E x) ≤ 2 ^ m ∧ LieSupportProjector 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ DifferentialGeneratingSystem.D) (hV : ∀ j ≤ i, V.BaseChangeCompatibility j (log_deriv_sum_eq_zero_of_prod_eq_one d)) (h3 : card differential_family_bound + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : DifferentialGeneratingSystem.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + DifferentialGeneratingSystem.s ≤ h) :
    FermionicVacuumRelations DifferentialGeneratingSystem i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (indexed_height_data (T := T) (J := J) E)
      (differential_height_of_family (Q := Fin W) (J := Fin (2 ^ (2 * k))) (PrimeAdicLiftingHypotheses := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => witt_sum_height_comparison h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (differential_family_bound ⊕ Equ_100 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, rea_104⟩ := log_terms_le_fractional_powers hk h4
  obtain ⟨role, h_loc_9652⟩ := exists_role_coverage (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (FiniteComparisonData := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using rea_104)
  have : Nonempty ((J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d) := ⟨.inr (.inl ())⟩
  have hS : card (AnalyticAlgebraicHypotheses J i d) ≤ card J * k + 1 := by
    simp only [AnalyticAlgebraicHypotheses, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : modular_matrix_space T → (J × differential_family_bound) ⊕ AnalyticAlgebraicHypotheses J i d → F,
      isi_100 DifferentialGeneratingSystem.D (∏ g, operator_family_lipschitz_bound (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ LieSupportProjector 0 (i + 1) (∏ g, operator_family_lipschitz_bound (y g)) := fun y =>
    ⟨is_polynomial_degree_bound.height_pow_bound_mono (is_polynomial_degree_bound.product_bound_le_pow_card_mul fun g => operator_family_degree_bound h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), LieSupportProjector.witt_filtration_finset_prod fun g _ => operator_family_support_projector _⟩
  have wed_100 : ∀ z : modular_matrix_space T → J × differential_family_bound → F, ∑ u : modular_matrix_space T → AnalyticAlgebraicHypotheses J i d → F, (∏ g, operator_family_lipschitz_bound (Sum.elim (z g) (u g))) *
      differential_height_of_family (T := T) (fun g => encode_role_coordinates role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, witt_linear_map φ * (β (fun k => z g (j, k)) φ : DifferentialHeightData) := by
    intro z
    simp only [differential_height_of_family, ← Finset.prod_mul_distrib]
    rw [sum_pi_prod_eq_prod_sum (fun g (u : AnalyticAlgebraicHypotheses J i d → F) =>
      operator_family_lipschitz_bound (Sum.elim (z g) u) * ∏ q, Deduction_1 fun p => encode_role_coordinates role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => role_encoding_product_formula h_loc_9652 e β (z g)
  refine ⟨AnalyticAlgebraicHypotheses J i d, inferInstance, fun y => ∏ g, operator_family_lipschitz_bound (y g), fun y => encode_role_coordinates role e β y, hS,
    (differential_height_family_condition.exists_column_choice_for_det_product (I := Unit) (T := T) (operator_bound_family (J := J) (differential_family_bound := differential_family_bound) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => extend_role_coordinate_dependence (role := role) (tag := fun y => extend_assignment e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (exists_bounded_power_expansion e β) (fun j k => extend_assignment_depends_on_coordinate e j k) (fun j k => depends_on_one_coordinate.exists_complex_lattice_realization _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine frame_kernel_comparison.flat_step_of_bounded_projectors (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [wed_100 z]
    exact height_data_comparison.witt_filtration_finset_prod fun g _ => height_data_comparison.witt_filtration_finset_prod fun j _ => hβ _
  · exact LieSupportProjector.pol_100 fun u _ => (LieSupportProjector.witt_filtration_finset_prod fun g _ => operator_family_support_projector _).mul
      (is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  · refine is_polynomial_degree_bound.height_pow_bound_mono (is_polynomial_degree_bound.height_sum_le_pow (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      is_polynomial_degree_bound.admissible_product_le_pow (hL _).1 (is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end Ari_102.PolynomialEliminationData.ModularCombinatorics
