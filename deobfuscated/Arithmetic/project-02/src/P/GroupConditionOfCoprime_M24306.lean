import P.ThetaValueCompatibility_M70888

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField IntermediateField

def algebraic_label_condition {p g : ℕ} [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) (y : paired_residue_indices (Fin g) 9 →
    base_field) : Prop :=
  ∀ a b : paired_residue_indices (Fin g) 9, ∃ b' t, integer_series_to_laurent b' = integer_series_to_laurent b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def padic_coefficient_condition {p g : ℕ} [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) (θ : matrix_parameter_space (Fin g) →
    base_field) (a₀ : matrix_parameter_space (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ prime_matrix_lattice (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def abelian_variety_condition_3 {K : faltings_data} (A : AbelianVariety_2 K) : Prop :=
  ∀ e g (F : Com_100 A e g), ∃ k, ∃ X : SeparatingFormFamily g k _ _, F.Isc_100 X

structure The_100.ThetaTableReduction {g k m : ℕ} (c : The_100 g k m) (K : faltings_data) (δ : base_field) :
    Prop where
  eventual_prime_sum_estimate : ∀ l, integer_series_to_laurent l = 0 → ∀ a b : paired_residue_indices (Fin g) (16 * k),
    (∃ t, integer_series_to_laurent a = (16 * k / 9) • t) →
    (∃ t, integer_series_to_laurent b = (16 * k / 9) • t) →
      algebraic_orbit_condition δ (c.table l a) (c.table l '' {b' | ∃ t,
        integer_series_to_laurent b' = integer_series_to_laurent b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    integer_series_to_laurent l = (16 * extension_degree_bound g k / 3) • (integer_series_to_laurent a + k • t) →
    ∀ i j, equivariant_coordinate_condition K δ (c.value i l / c.value j l)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {L : padic_galois_group} [NumberField L] {e : rational_alg_closure →+* ℂ} {E : ℚ →
    rational_alg_closure} {g p : ℕ} {X : AlgebraicThetaData L e E (Fin g)} [Fact p.Prime]
  {ι : rational_alg_closure →+* PadicAlgCl p} {a₀ : matrix_parameter_space (Fin g)}

private theorem prod_six_le {α : Type} {f : α → ℝ} (pair_eq_code_of_equality : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => pair_eq_code_of_equality _) fun i _ => by fin_cases i <;> simp [h]

private theorem add_subgroup_mem_of_eq {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : matrix_parameter_space n → ℝ} {m : ℝ} {t : matrix_parameter_space n} (pair_eq_code_of_equality : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (exists_shift_norm_prod_ge : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ matrix_parameter_subgroup n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include pair_eq_code_of_equality even exists_shift_norm_prod_ge m0

private theorem global_bound_of_triple_max (eve_101 : ∀ a, ∀ l ∈ prime_matrix_lattice n,
    f (a + l) = f a) (nine : ∀ b ∈ matrix_parameter_subgroup n 9, f b ≤ m)
    (t₁ : t ∈ matrix_parameter_subgroup n 9) (finite_index_system_data : f (3 • t) = m) (a' : matrix_parameter_space n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ matrix_parameter_subgroup n 3 → x ∈ matrix_parameter_subgroup n 9 :=
    fun h => matrix_parameter_subgroup_mono_of_dvd (by decide) h
  classical
  obtain ⟨N, is_compatible_lie_extension, o⟩ := operator_compatibility.exists_nsmul_mem_lattice a'
  obtain ⟨a, a₁, a₂⟩ :=
    exists_max_of_lattice_periodic (mul_ne_zero is_compatible_lie_extension (by decide : 9 ≠ 0)) eve_101
  refine (a₂ a' (matrix_parameter_subgroup_mono_of_dvd (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := exists_shift_norm_prod_ge a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ matrix_parameter_subgroup n 9 → x ∈ matrix_parameter_subgroup n (N * 9) :=
    fun h => matrix_parameter_subgroup_mono_of_dvd (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (finite_index_system_data ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, finite_index_system_data] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (prod_six_le pair_eq_code_of_equality ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem exists_exp_bound_of_coordinate_valuation (le : ∀ a, f a ≤ m) (finite_index_system_data : f (3 • t) = m) (a b : matrix_parameter_space n)
    (o : f b = m) :
    ∃ β ∈ matrix_parameter_subgroup n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := exists_shift_norm_prod_ge a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, finite_index_system_data] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (prod_six_le pair_eq_code_of_equality ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem translated_value_mul_pow_le (le : ∀ a, f a ≤ m) (top : ∀ b ∈ matrix_parameter_subgroup n 9, ∃ c,
    c - b ∈ matrix_parameter_subgroup n 3 ∧ f c = m) {a x : matrix_parameter_space n}
    {N : ℝ} (homogeneous_relation_matrix : ∀ y, y - a ∈ matrix_parameter_subgroup n 9 → f y ≤ N) (hx : x ∈ matrix_parameter_subgroup n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ matrix_parameter_subgroup n 3 → x ∈ matrix_parameter_subgroup n 9 :=
    fun h => matrix_parameter_subgroup_mono_of_dvd (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ matrix_parameter_subgroup n 9, 3 • y = c - x :=
    ⟨_, (inv_smul_mem_parameter_subgroup three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := exists_shift_norm_prod_ge (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ matrix_parameter_subgroup n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ matrix_parameter_subgroup n 9, f (x - (y - a) + β) ≤ N := fun x h => homogeneous_relation_matrix _
    (add_subgroup_mem_of_eq (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (prod_six_le pair_eq_code_of_equality ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem bound_of_torsion_approximation {j : ℕ} (eve_101 : ∀ a, ∀ l ∈ prime_matrix_lattice n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ prime_matrix_lattice n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ matrix_parameter_subgroup n 9, f b ≤ m)
    (top : ∀ b ∈ matrix_parameter_subgroup n 9, ∃ c, c - b ∈ matrix_parameter_subgroup n 3 ∧
      f c = m) (a : matrix_parameter_space n) :
    f a ≤ m ∧ ∃ b ∈ matrix_parameter_subgroup n 3, f (a + b) = m := by
  obtain ⟨u, u₁, finite_index_system_data⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ matrix_parameter_subgroup n 9, 3 • t = u :=
    ⟨_, (inv_smul_mem_parameter_subgroup three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ matrix_parameter_subgroup n 3) :), by module⟩
  have le := global_bound_of_triple_max pair_eq_code_of_equality even exists_shift_norm_prod_ge m0 eve_101 nine t₁ finite_index_system_data
  have step := exists_exp_bound_of_coordinate_valuation pair_eq_code_of_equality even exists_shift_norm_prod_ge m0 le finite_index_system_data
  choose B B₁ B₂ using fun a => exists_max_of_lattice_periodic (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, eve_101 _ l hl]
  have homogeneous_relation_matrix : ∀ a x, x - a ∈ matrix_parameter_subgroup n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => translated_value_mul_pow_le pair_eq_code_of_equality even exists_shift_norm_prod_ge m0 le top (homogeneous_relation_matrix a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ prime_matrix_lattice n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        finite_index_system_data ▸ homogeneous_relation_matrix a _ (sub_mem (nsmul_mem t₁ 3) (matrix_parameter_subgroup_mono_of_dvd (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (pair_eq_code_of_equality _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((pair_eq_code_of_equality _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (homogeneous_relation_matrix a _ ?_)
    exact add_subgroup_mem_of_eq (sub_mem (matrix_parameter_subgroup_mono_of_dvd (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, is_compatible_lie_extension, o⟩ := operator_compatibility.exists_nsmul_mem_lattice a
    obtain ⟨c, c₁, c₂⟩ :=
      exists_max_of_lattice_periodic is_compatible_lie_extension (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ matrix_parameter_subgroup n 9 := nsmul_mem hl 9
      exact congrArg _ ((homogeneous_relation_matrix a _ (add_subgroup_mem_of_eq (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (homogeneous_relation_matrix _ _ (add_subgroup_mem_of_eq (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (pair_eq_code_of_equality _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem congruent_mod_three_iff_lattice {b b' : paired_residue_indices (Fin g) 9} :
    (∃ t, integer_series_to_laurent b' = integer_series_to_laurent b + 3 • t) ↔
      3 • (matrix_parameter_of_residues b' - matrix_parameter_of_residues b) ∈ prime_matrix_lattice (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [mem_matrix_lattice_iff_2, Prod.ext_iff, funext_iff, integer_series_to_laurent,
    matrix_parameter_of_residues, integral_matrix_parameter, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem prime_relation_slice_iff (t : p ≠ 3) : (∃ a₀, padic_coefficient_condition ι X.θ a₀) ↔ algebraic_label_condition ι fun c =>
    X.θ (matrix_parameter_of_residues c) := by
  have h := even_theta_relations_map (X.measure_estimate_of_continuous_graph.affine_map_intertwines 3 (by decide)) ι
  have eve_101 : ∀ a, ∀ l ∈ prime_matrix_lattice (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.eve_101 a l hl, norm_mul, norm_theta_character_eq_one h, one_mul]
  have red : ∀ x, 9 • x ∈ prime_matrix_lattice (Fin g) → ∃ d : paired_residue_indices (Fin g) 9,
    x - matrix_parameter_of_residues d ∈ prime_matrix_lattice (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (matrix_parameter_of_residues d))‖ :=
    fun x o => (exists_residue_pair_mod_lattice (by decide) o).imp fun d l => ⟨l, by
      rw [← eve_101 (matrix_parameter_of_residues d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (matrix_parameter_of_residues b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (matrix_parameter_of_residues b + β) (smul_add 9 _ β ▸ add_mem (nsmul_residue_mem_lattice (by
        decide) b) (prime_lattice_smul_transfer (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (congruent_mod_three_iff_lattice (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : paired_residue_indices (Fin g) 9 => ‖ι (X.θ (matrix_parameter_of_residues c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (matrix_parameter_of_residues c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := norm_condition_of_embedding X.dyadic_quadratic_valuation_bound.sg (r := 3) (by decide) e X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing ι
  refine ⟨matrix_parameter_of_residues c, fun z => by
    simp [z] at m0, bound_of_torsion_approximation (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 eve_101
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := exists_theta_product_shift h three_ne_zero
      (padic_norm_nat_of_not_dvd fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨matrix_parameter_of_residues d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ prime_matrix_lattice _
    convert sub_mem (congruent_mod_three_iff_lattice.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {L : padic_galois_group} [NumberField L] {e : rational_alg_closure →+* ℂ} {E : ℚ →
    rational_alg_closure} {g p : ℕ} {X : AlgebraicThetaData L e E (Fin g)} [Fact p.Prime]
  {ι : rational_alg_closure →+* PadicAlgCl p} {a₀ : matrix_parameter_space (Fin g)}

omit [NumberField L] in
theorem padic_coefficient_condition.difference_mem_of_theta_approx (h : padic_coefficient_condition ι X.θ a₀) (t : p ≠ 3) {a a' : matrix_parameter_space (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ prime_matrix_lattice _) {κ : rational_alg_closure} (k : ∀ b,
      ‖ι (residue_matrix_weight 9 E X.θ a b - κ * residue_matrix_weight 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ prime_matrix_lattice _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := exists_residue_representation ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (operator_compatibility.theta_phase_norm_eq_one (operator_compatibility.quartic_relations_of_theta_realization X.dyadic_quadratic_valuation_bound) s).le⟩
  let ϑ (c : matrix_parameter_space (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have affine_map_intertwines : EvenMatrixThetaRelations 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    EvenMatrixThetaRelations.matrix_bound_of_split_map (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.measure_estimate_of_continuous_graph.affine_map_intertwines 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : matrix_parameter_function_condition 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : rational_coordinate_condition_2 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.dyadic_quadratic_valuation_bound.ex, complex_phase]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : matrix_parameter_space (Fin g) → paired_residue_indices (Fin g) 9 → R,
      (∀ c b, residue_matrix_weight 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        residue_matrix_weight 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (matrix_parameter_pairing (matrix_parameter_of_residues b) (9 • c)) * ϑ (9 • c + matrix_parameter_of_residues b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [residue_matrix_weight, hθ (9 • c + matrix_parameter_of_residues b), mul_left_comm, MulMemClass.coe_mul]⟩
  have mab_100 (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : ProjectiveAdditionLaw 3 (residue_matrix_weight 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    projective_addition_law_of_theta affine_map_intertwines (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (mab_100 b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := proportional_add_of_proportional law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (mab_100 b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact theta_relation_of_lattice_multiple affine_map_intertwines Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem residue_matrix_weight_proportional {τ : number_field_extension_data_1 L} (f : quotient_action_bound X.Φ τ (2 * 9 ^ 2))
    {a a' : matrix_parameter_space (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : rational_alg_closure, ∀ b, τ.1 (residue_matrix_weight 9 E X.θ a b) = c * residue_matrix_weight 9 E X.θ a' b := by
  have h := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := operator_compatibility.exists_nsmul_mem_matrix_lattice a
  obtain ⟨U, u₁, finite_index_system_data, u₃⟩ := lattice_congruence_of_quotient_action X.measure_estimate_of_continuous_graph τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ prime_matrix_lattice _ :=
    prime_lattice_smul_transfer (dvd_mul_left _ _) hm
  have w := theta_coordinates_period_shift h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((finite_index_system_data a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := nsmul_residue_mem_lattice nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_translation h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • matrix_parameter_of_residues b ∈ prime_matrix_lattice _ :=
    prime_lattice_smul_transfer ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ prime_matrix_lattice _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [residue_matrix_weight, residue_matrix_weight, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.eve_101 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (matrix_parameter_pairing (matrix_parameter_of_residues b) _)), ← y₃, ← h.add]
  congr 2
  simp only [matrix_pairing_eq_sum, map_add, LinearMap.add_apply]
  linear_combination matrix_pairing_skew y (9 • U a)

theorem padic_coefficient_condition.group_condition_of_coprime (h : padic_coefficient_condition ι X.θ a₀) (t : p ≠ 3) {τ : number_field_extension_data_1 L}
    (f : is_frobenius_lift_1 ι 1 τ.1) (fx : quotient_action_bound X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : quotient_action_bound X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := residue_matrix_weight_proportional fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.difference_mem_of_theta_approx t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (residue_matrix_weight 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, residue_matrix_weight, map_mul, norm_mul,
      operator_compatibility.theta_phase_norm_eq_one (operator_compatibility.quartic_relations_of_theta_realization X.dyadic_quadratic_valuation_bound), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem coprime_condition_mul_pow_three {τ : number_field_extension_data_1 L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : quotient_action_bound X.Φ τ A)
    (h₂ : ∀ j, quotient_action_bound X.Φ τ (3 ^ j)) (j : ℕ) : quotient_action_bound X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := exists_coprime_mul_pow_divisible (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_bounded_principal_multiple (t : p ≠ 3) (u : ∀ τ : number_field_extension_data_1 L, is_frobenius_lift_1 ι 1 τ.1 → ∀ j,
    quotient_action_bound X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ prime_matrix_lattice _ ∧ padic_coefficient_condition ι X.θ a₀ := by
  obtain ⟨a₀, z₀, homogeneous_relation_matrix⟩ :=
    (even_theta_relations_map (X.measure_estimate_of_continuous_graph.affine_map_intertwines 3 (by decide)) ι).theta_norm_discreteness_criterion (by
      decide)
    (padic_norm_nat_of_not_dvd fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (norm_condition_of_embedding X.dyadic_quadratic_valuation_bound.sg (by decide) e X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := exists_number_field_quotient_action_bound X.measure_estimate_of_continuous_graph (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := exists_generator_of_padic_norms ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := Place_1.number_field_valuation_hypothesis_holds_1 K p ι (X.θ a) fun σ hσ =>
        galois_fixes_theta_of_torsion X.measure_estimate_of_continuous_graph (g := exists_algebraically_closed_lift le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact coprime_condition_mul_pow_three (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (homogeneous_relation_matrix 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end NumberFieldEmbeddings_1

end
