import P.PairedBoundOfEightDvd_M46926
import P.ThetaTableReduction_M25865

namespace NumberFieldEmbeddings_1

open Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106 finite_place_sum finite_place_sum.K

variable {L : Equ_100} [NumberField L] {e : Alg_100 →+* ℂ} {E : ℚ → Alg_100} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : Alg_100 →+* PadicAlgCl p} {a₀ : auxiliary_index_type (Fin g)}

private theorem prod_six_le {α : Type} {f : α → ℝ} (pair_eq_code_of_equality : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => pair_eq_code_of_equality _) fun i _ => by fin_cases i <;> simp [h]

private theorem add_subgroup_mem_of_eq {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : auxiliary_index_type n → ℝ} {m : ℝ} {t : auxiliary_index_type n} (pair_eq_code_of_equality : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (exists_shift_norm_prod_ge : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ MultivariatePolynomialMaps.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include pair_eq_code_of_equality even exists_shift_norm_prod_ge m0

private theorem global_bound_of_triple_max (eve_101 : ∀ a, ∀ l ∈ NondegenerateAdjointRepresentation n, f (a + l) = f a) (nine : ∀ b ∈ MultivariatePolynomialMaps.T n 9, f b ≤ m)
    (t₁ : t ∈ MultivariatePolynomialMaps.T n 9) (finite_index_system_data : f (3 • t) = m) (a' : auxiliary_index_type n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ MultivariatePolynomialMaps.T n 3 → x ∈ MultivariatePolynomialMaps.T n 9 := fun h => MultivariatePolynomialMaps.cubic_splitting_bound (by decide) h
  classical
  obtain ⟨N, is_compatible_lie_extension, o⟩ := exists_nsmul_mem_adjoint a'
  obtain ⟨a, a₁, a₂⟩ := MultivariatePolynomialMaps.exists_nonzero_sup_valuation (mul_ne_zero is_compatible_lie_extension (by decide : 9 ≠ 0)) eve_101
  refine (a₂ a' (MultivariatePolynomialMaps.cubic_splitting_bound (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := exists_shift_norm_prod_ge a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ MultivariatePolynomialMaps.T n 9 → x ∈ MultivariatePolynomialMaps.T n (N * 9) := fun h => MultivariatePolynomialMaps.cubic_splitting_bound (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (finite_index_system_data ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, finite_index_system_data] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (prod_six_le pair_eq_code_of_equality ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem exists_exp_bound_of_coordinate_valuation (le : ∀ a, f a ≤ m) (finite_index_system_data : f (3 • t) = m) (a b : auxiliary_index_type n) (o : f b = m) :
    ∃ β ∈ MultivariatePolynomialMaps.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := exists_shift_norm_prod_ge a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, finite_index_system_data] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (prod_six_le pair_eq_code_of_equality ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem translated_value_mul_pow_le (le : ∀ a, f a ≤ m) (top : ∀ b ∈ MultivariatePolynomialMaps.T n 9, ∃ c, c - b ∈ MultivariatePolynomialMaps.T n 3 ∧ f c = m) {a x : auxiliary_index_type n}
    {N : ℝ} (homogeneous_relation_matrix : ∀ y, y - a ∈ MultivariatePolynomialMaps.T n 9 → f y ≤ N) (hx : x ∈ MultivariatePolynomialMaps.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ MultivariatePolynomialMaps.T n 3 → x ∈ MultivariatePolynomialMaps.T n 9 := fun h => MultivariatePolynomialMaps.cubic_splitting_bound (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ MultivariatePolynomialMaps.T n 9, 3 • y = c - x := ⟨_, (MultivariatePolynomialMaps.inv_smul_mem_scaled_level three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := exists_shift_norm_prod_ge (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ MultivariatePolynomialMaps.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ MultivariatePolynomialMaps.T n 9, f (x - (y - a) + β) ≤ N := fun x h => homogeneous_relation_matrix _
    (add_subgroup_mem_of_eq (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (prod_six_le pair_eq_code_of_equality ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem bound_of_torsion_approximation {j : ℕ} (eve_101 : ∀ a, ∀ l ∈ NondegenerateAdjointRepresentation n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ NondegenerateAdjointRepresentation n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ MultivariatePolynomialMaps.T n 9, f b ≤ m)
    (top : ∀ b ∈ MultivariatePolynomialMaps.T n 9, ∃ c, c - b ∈ MultivariatePolynomialMaps.T n 3 ∧ f c = m) (a : auxiliary_index_type n) :
    f a ≤ m ∧ ∃ b ∈ MultivariatePolynomialMaps.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, finite_index_system_data⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ MultivariatePolynomialMaps.T n 9, 3 • t = u :=
    ⟨_, (MultivariatePolynomialMaps.inv_smul_mem_scaled_level three_ne_zero (sub_zero u ▸ u₁ : u ∈ MultivariatePolynomialMaps.T n 3) :), by module⟩
  have le := global_bound_of_triple_max pair_eq_code_of_equality even exists_shift_norm_prod_ge m0 eve_101 nine t₁ finite_index_system_data
  have step := exists_exp_bound_of_coordinate_valuation pair_eq_code_of_equality even exists_shift_norm_prod_ge m0 le finite_index_system_data
  choose B B₁ B₂ using fun a => MultivariatePolynomialMaps.exists_nonzero_sup_valuation (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, eve_101 _ l hl]
  have homogeneous_relation_matrix : ∀ a x, x - a ∈ MultivariatePolynomialMaps.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => translated_value_mul_pow_le pair_eq_code_of_equality even exists_shift_norm_prod_ge m0 le top (homogeneous_relation_matrix a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ NondegenerateAdjointRepresentation n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => finite_index_system_data ▸ homogeneous_relation_matrix a _ (sub_mem (nsmul_mem t₁ 3) (MultivariatePolynomialMaps.cubic_splitting_bound (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (pair_eq_code_of_equality _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((pair_eq_code_of_equality _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (homogeneous_relation_matrix a _ ?_)
    exact add_subgroup_mem_of_eq (sub_mem (MultivariatePolynomialMaps.cubic_splitting_bound (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, is_compatible_lie_extension, o⟩ := exists_nsmul_mem_adjoint a
    obtain ⟨c, c₁, c₂⟩ := MultivariatePolynomialMaps.exists_nonzero_sup_valuation is_compatible_lie_extension (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ MultivariatePolynomialMaps.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((homogeneous_relation_matrix a _ (add_subgroup_mem_of_eq (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (homogeneous_relation_matrix _ _ (add_subgroup_mem_of_eq (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (pair_eq_code_of_equality _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem quadratic_slice_difference_mem {b b' : FiniteRelationWitnesses (Fin g) 9} :
    (∃ t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 3 • t) ↔ 3 • (exists_coordinate_slice_degree_lt_three b' - exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [MonomialExpansion.mem_lattice_iff_int_pair, Prod.ext_iff, funext_iff, AdjointGeneratingTriple.up, exists_coordinate_slice_degree_lt_three, MonomialExpansion.polynomial_index_of_pair, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem prime_relation_slice_iff (t : p ≠ 3) : (∃ a₀, padic_coefficient_condition ι X.θ a₀) ↔ algebraic_label_condition ι fun c => X.θ (exists_coordinate_slice_degree_lt_three c) := by
  have h := even_theta_character_map (X.measure_estimate_of_continuous_graph.affine_map_intertwines 3 (by decide)) ι
  have eve_101 : ∀ a, ∀ l ∈ NondegenerateAdjointRepresentation (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.eve_101 a l hl, norm_mul, MultivariatePolynomialMaps.norm_theta_character h, one_mul]
  have red : ∀ x, 9 • x ∈ NondegenerateAdjointRepresentation (Fin g) → ∃ d : FiniteRelationWitnesses (Fin g) 9, x - exists_coordinate_slice_degree_lt_three d ∈ NondegenerateAdjointRepresentation (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (exists_coordinate_slice_degree_lt_three d))‖ :=
    fun x o => (PolynomialSystems.exists_relation_mod_adjoint (by decide) o).imp fun d l => ⟨l, by rw [← eve_101 (exists_coordinate_slice_degree_lt_three d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (exists_coordinate_slice_degree_lt_three b)).2
    obtain ⟨d, d₁, d₂⟩ := red (exists_coordinate_slice_degree_lt_three b + β) (smul_add 9 _ β ▸ add_mem (PolynomialSystems.smul_coordinate_mem (by decide) b) (adjoint_mem_of_dvd (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (quadratic_slice_difference_mem (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : FiniteRelationWitnesses (Fin g) 9 => ‖ι (X.θ (exists_coordinate_slice_degree_lt_three c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (exists_coordinate_slice_degree_lt_three c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := polynomial_subspace_of_embedding X.dyadic_quadratic_valuation_bound.sg (r := 3) (by decide) e X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing ι
  refine ⟨exists_coordinate_slice_degree_lt_three c, fun z => by simp [z] at m0, bound_of_torsion_approximation (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 eve_101
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := MultivariatePolynomialMaps.exists_shift_norm_prod_ge h three_ne_zero (padic_norm_nat_eq_one fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨exists_coordinate_slice_degree_lt_three d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ NondegenerateAdjointRepresentation _
    convert sub_mem (quadratic_slice_difference_mem.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end NumberFieldEmbeddings_1
