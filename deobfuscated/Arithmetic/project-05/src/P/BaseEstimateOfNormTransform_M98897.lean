import P.ExistsNonzeroMaximalMinor_M40721
import P.ExistsBoundedLocalIdealExpansion_M16529
import P.TranslatedFrame_M19585

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (matrix_parameter_space (Fin g))} {a a' a'' b b' l t : matrix_parameter_space (Fin g)}

theorem reindex_add (a b : matrix_parameter_space (Fin g)) :
    geometric_differential (a + b) = geometric_differential a + geometric_differential b := by ext <;> simp [geometric_differential]

theorem indexing_zero : geometric_differential (0 : matrix_parameter_space (Fin g)) = 0 := by ext <;> simp [geometric_differential]

theorem reindex_smul_1 (c : ℚ) (a : matrix_parameter_space (Fin g)) :
    geometric_differential (c • a) = (c : ℝ) • geometric_differential a := by ext <;> simp [geometric_differential]

theorem reindex_nsmul_1 (c : ℕ) (a : matrix_parameter_space (Fin g)) :
    geometric_differential (c • a) = (c : ℝ) • geometric_differential a := by ext <;> simp [geometric_differential]

theorem differential_of_residues (b : paired_residue_indices (Fin g) m) :
    geometric_differential (matrix_parameter_of_residues b) = residue_period_coordinates b := by
      ext <;> simp [geometric_differential, matrix_parameter_of_residues, residue_period_coordinates]

theorem pairing_geometric_differential (a b : matrix_parameter_space (Fin g)) :
    real_pairing (geometric_differential a) (geometric_differential b) = matrix_parameter_pairing a b := by
      simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]

private theorem substitution_add_left (a a' b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing (a + a') b = matrix_parameter_pairing a b + matrix_parameter_pairing a' b := by
      simp [matrix_parameter_pairing]; ring

private theorem substitution_add_right (a b b' : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing a (b + b') = matrix_parameter_pairing a b + matrix_parameter_pairing a b' := by
      simp [matrix_parameter_pairing]; ring

private theorem substitution_smul_left (c : ℚ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing (c • a) b = c * matrix_parameter_pairing a b := by simp [matrix_parameter_pairing]; ring

private theorem auxiliary_substitution_smul_right (c : ℚ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing a (c • b) = c * matrix_parameter_pairing a b := by simp [matrix_parameter_pairing]; ring

theorem auxiliary_substitution_nsmul_left (c : ℕ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing (c • a) b = c * matrix_parameter_pairing a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, substitution_smul_left]

theorem substitution_smul_right (c : ℕ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing a (c • b) = c * matrix_parameter_pairing a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, auxiliary_substitution_smul_right]

theorem auxiliary_substitution_skew_1 (a b : matrix_parameter_space (Fin g)) : matrix_parameter_pairing a b = -matrix_parameter_pairing b a := by
  simp [matrix_parameter_pairing, dotProduct_comm]

theorem nsmul_inv_smul (n₀ : n ≠ 0) (a : matrix_parameter_space (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def lattice_pair_index_1 (l : (Fin g → ℤ) × (Fin g → ℤ)) : matrix_parameter_space (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem reindex_lattice_embedding (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    geometric_differential (lattice_pair_index_1 l) = period_lattice_vector l := by
  ext <;> simp [geometric_differential, period_lattice_vector, lattice_pair_index_1]

theorem mem_lattice_range_iff : a ∈ prime_matrix_lattice (Fin g) ↔ ∃ l, a = lattice_pair_index_1 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [lattice_pair_index_1, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [lattice_pair_index_1]⟩, fun i _ => ⟨l.2 i, by simp [lattice_pair_index_1]⟩⟩

theorem lattice_pair_index_mem (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    lattice_pair_index_1 l ∈ prime_matrix_lattice (Fin g) :=
  mem_lattice_range_iff.2 ⟨l, rfl⟩

theorem geometric_differential_injective_1 : Function.Injective (geometric_differential : matrix_parameter_space (Fin g) → period_coordinate_space (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem exists_integer_substitution (ha : a ∈ prime_matrix_lattice (Fin g)) (hb : b ∈ prime_matrix_lattice (Fin g)) :
    ∃ z : ℤ, matrix_parameter_pairing a b = z := by
  obtain ⟨l, rfl⟩ := mem_lattice_range_iff.1 ha
  obtain ⟨l', rfl⟩ := mem_lattice_range_iff.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [matrix_parameter_pairing, lattice_pair_index_1, dotProduct]⟩

theorem mem_of_integral_substitutions (h : ∀ l ∈ prime_matrix_lattice (Fin g), ∃ z : ℤ, matrix_parameter_pairing l a = z) :
    a ∈ prime_matrix_lattice (Fin g) := by
  obtain ⟨l, e⟩ :=
    exists_lattice_vector_of_integral_pairing (x := geometric_differential a) fun l =>
    (h _ (lattice_pair_index_mem l)).imp fun z hz => by
    rw [← reindex_lattice_embedding, pairing_geometric_differential, hz, Rat.cast_intCast]
  exact mem_lattice_range_iff.2 ⟨l, geometric_differential_injective_1 (by rw [e, reindex_lattice_embedding])⟩

theorem exists_preimage_of_nsmul_kernel {x : period_coordinate_space (Fin g)} (h : admissible_period_coordinates x) :
    ∃ a, geometric_differential a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • lattice_pair_index_1 l, by
    rw [reindex_smul_1, reindex_lattice_embedding, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem exists_nonzero_multiple_mem (a : matrix_parameter_space (Fin g)) :
    ∃ n ≠ 0, n • a ∈ prime_matrix_lattice (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem smul_mem_of_dvd_1 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace TranslatedFrame

variable {u v : AddMonoid.End (matrix_parameter_space (Fin g) ⧸ L)}

theorem add (h : TranslatedFrame u n a a') (h' : TranslatedFrame u n b b') : TranslatedFrame u n (a + b) (a' + b') := by
  rw [TranslatedFrame, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem local_data_add_nsmul (h : TranslatedFrame u n a a') (c : ℕ) : TranslatedFrame u n (c • a) (c • a') := by
  rw [TranslatedFrame, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem filtration_fiber_inv_pow_smul (h : TranslatedFrame u (n * m) a a') : TranslatedFrame u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [TranslatedFrame, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : TranslatedFrame u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : TranslatedFrame u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [nsmul_inv_smul (right_ne_zero_of_mul n₀)] using h.filtration_fiber_inv_pow_smul.local_data_add_nsmul c

theorem difference_mem_of_theta_approx (h : TranslatedFrame u n a a') (h' : TranslatedFrame u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, nsmul_inv_smul n₀, nsmul_inv_smul n₀, add_neg_cancel_left]⟩

theorem nsmul_mem_of_mem_kernel (h : TranslatedFrame u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).local_data_add_nsmul m
  rw [TranslatedFrame, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem cancel_nonzero_differentiable_factor (h : TranslatedFrame (v * u) n a a'') (h' : TranslatedFrame u n a a') : TranslatedFrame v n a' a'' := by
  rw [TranslatedFrame, ← h', ← h]
  rfl

end TranslatedFrame

namespace ComplexTorusAction

variable {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ}

variable (X) in
theorem exists_smul_mem_bounded_closure (a : matrix_parameter_space (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := exists_nonzero_multiple_mem a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem exists_integer_substitution (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, matrix_parameter_pairing a b = z :=
  NumberFieldEmbeddings_1.exists_integer_substitution (X.le ha) (X.le hb)

theorem exists_finite_congruence_representatives_1 (σ : Γ) (n₀ : n ≠ 0) (a : matrix_parameter_space (Fin g)) :
    ∃ a', TranslatedFrame (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : matrix_parameter_space (Fin g)))
  exact ⟨n • y, by rw [TranslatedFrame, smul_comm, nsmul_inv_smul n₀, hy]⟩

theorem TranslatedFrame.integral_condition_of_dvd {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : TranslatedFrame (X.action σ) n a a') :
    TranslatedFrame (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem translated_frame_inv (h : TranslatedFrame (X.action σ) n a a') : TranslatedFrame (X.action σ⁻¹) n a' a :=
  TranslatedFrame.cancel_nonzero_differentiable_factor (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem exists_translated_frame_preserving_torsion (σ : Γ) (n₀ : n ≠ 0) (a' : matrix_parameter_space (Fin g)) :
    ∃ a, TranslatedFrame (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (exists_finite_congruence_representatives_1 σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using translated_frame_inv h, fun _ => h.nsmul_mem_of_mem_kernel n₀⟩

theorem ex_auxiliary_substitution_congr {b b' : matrix_parameter_space (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : TranslatedFrame (X.action σ) (2 * n) a a') (h' : TranslatedFrame (X.action σ) (2 * n) b b') :
    σ.1 (complex_phase (matrix_parameter_pairing a b : ℚ)) = complex_phase (matrix_parameter_pairing a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_finite_congruence_representatives_1 (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := exists_finite_congruence_representatives_1 (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.difference_mem_of_theta_approx (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.difference_mem_of_theta_approx (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := exists_integer_substitution (h.nsmul_mem_of_mem_kernel n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := exists_integer_substitution hl (h'.nsmul_mem_of_mem_kernel n₁ hb)
  obtain ⟨z₃, h₃⟩ := exists_integer_substitution hl hl'
  refine complex_phase_eq_of_even_shift_1 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [auxiliary_substitution_nsmul_left] at h₁
  rw [substitution_smul_right] at h₂
  simp only [substitution_add_left, substitution_add_right, auxiliary_substitution_nsmul_left, substitution_smul_right, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end ComplexTorusAction

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (matrix_parameter_space (Fin g))}
    {F F' F'' G G' : period_coordinate_space (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ τ : Γ} {a a' t t' : matrix_parameter_space (Fin g)}

def subgroup_level_condition (L : AddSubgroup (matrix_parameter_space (Fin g))) (q : ℕ) (t : matrix_parameter_space (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * matrix_parameter_pairing t l = z

def theta_function_space (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (matrix_parameter_space (Fin g))) (q : ℕ) :
    Submodule ℂ (period_coordinate_space (Fin g) → ℂ) where
  carrier := {F | period_function_condition_1 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem period_function_condition_1.mul (h : period_function_condition_1 Ω L q F) (h' : period_function_condition_1 Ω L q' G) :
    period_function_condition_1 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, complex_phase_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [stable_of_integral_pairing, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, complex_phase_add]
    ring

theorem period_function_condition_1.base_estimate_of_norm_transform (h_mem_2487 : is_period_matrix Ω) (h : period_function_condition_1 Ω L q F)
    (ht : subgroup_level_condition L q t) :
    period_function_condition_1 Ω L q (stable_of_integral_pairing q (geometric_differential t) F) := by
  refine ⟨h.1.stable_of_integral_pairing h_mem_2487 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [phase_translate_comp, phase_translate_comp, add_comm,
    pairing_geometric_differential, pairing_geometric_differential, auxiliary_substitution_skew_1 l]
  refine congrArg (· • _) (complex_phase_eq_of_even_shift_1 z ?_)
  have : (q : ℂ) * (matrix_parameter_pairing t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem eq_zero_of_vanishes_on_chain (h_arg_9914 : is_period_matrix Ω) {c : ℝ} (h : period_transformation_law Ω c F)
    (z : ∀ a, F (geometric_differential a) = 0) : F = 0 := by
  exact h.continuous_of_power_perturbation_bound.ext_on dense_admissible_period_coordinates continuous_zero fun x hx =>
    (exists_preimage_of_nsmul_kernel hx).elim fun a e => e ▸ z a

theorem torsion_translate_ne_zero (h_mem_2487 : is_period_matrix Ω) (r₀ : r ≠ 0) (t : matrix_parameter_space (Fin g)) :
    exists_torsion_scalar_translate Ω r t ≠ 0 := by
  refine fun e => h_mem_2487.theta_value_ne_zero (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - geometric_differential t))
  rw [exists_torsion_scalar_translate, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), stable_of_integral_pairing, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (complex_phase_ne_zero _)

theorem differentiable_germ_smul {c : ℝ} (h : period_transformation_law Ω c F) (s : ℝ) :
    period_transformation_law Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : complexify_vector_1 (s • v) = (s : ℂ) • complexify_vector_1 v :=
    funext fun i => by simp [complexify_vector_1]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : period_vector Ω (s • x) = (s : ℂ) • period_vector Ω x := by
    simp only [period_vector, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem pairing_smul_equivariance (c s : ℝ) (b : period_coordinate_space (Fin g)) (F : period_coordinate_space (Fin g) → ℂ) :
    (stable_of_integral_pairing (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      stable_of_integral_pairing c (s • b) F (s • x) := by
  funext x
  rw [stable_of_integral_pairing, stable_of_integral_pairing, smul_add, real_pairing_smul_left_1, real_pairing_smul_right_2]
  congr 2
  push_cast
  ring

private theorem differential_scaling (a : matrix_parameter_space (Fin g)) (G : period_coordinate_space (Fin g) → ℂ) :
    (stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential a) fun x => G ((r : ℝ) • x)) = fun x =>
      stable_of_integral_pairing 1 (geometric_differential (r • a)) G ((r : ℝ) • x) := by
  rw [reindex_nsmul_1, ← pairing_smul_equivariance, mul_one, Nat.cast_pow]

private theorem exists_unit_scale_germ (r₀ : r ≠ 0) (h : period_transformation_law Ω (r ^ 2 : ℕ) F) :
    ∃ G, period_transformation_law Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using differentiable_germ_smul h (r : ℝ)⁻¹

private theorem eq_of_precomp_smul_eq (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem torsion_translate_scaling (a t : matrix_parameter_space (Fin g)) :
    stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential a) (exists_torsion_scalar_translate Ω r t) =
    complex_phase (matrix_parameter_pairing t (r • a) : ℚ) • exists_torsion_scalar_translate Ω r (r • a + t) := by
  refine (differential_scaling a _).trans (funext fun x => ?_)
  simp [phase_translate_comp, pairing_geometric_differential, exists_torsion_scalar_translate, reindex_add]

theorem exists_scalar_multiple_of_translate (h_mem_2487 : is_period_matrix Ω) (r₀ : r ≠ 0) (h : period_transformation_law Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ prime_matrix_lattice _ →
    stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential a) F = complex_phase ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • exists_torsion_scalar_translate Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ r₀ h
  refine (h_mem_2487.exists_smul_theta_of_periods hG fun l => eq_of_precomp_smul_eq r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, exists_torsion_scalar_translate, stable_of_integral_pairing, indexing_zero, real_pairing, complex_phase]
  have := e ((r : ℚ)⁻¹ • lattice_pair_index_1 l) ((nsmul_inv_smul r₀ _).symm ▸ lattice_pair_index_mem l)
  rw [differential_scaling, nsmul_inv_smul r₀, reindex_lattice_embedding] at this
  rw [this, ← complex_phase_eq_neg_one_pow]
  exact congrArg (complex_phase · • _) (by simp [lattice_pair_index_1, dotProduct])

theorem torsion_translate_pairing_formula (h_mem_2487 : is_period_matrix Ω) (ha : r • a ∈ prime_matrix_lattice _)
    (t : matrix_parameter_space (Fin g)) : stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential a) (exists_torsion_scalar_translate Ω r t) =
    complex_phase ((r • a).1 ⬝ᵥ (r • a).2 + 2 * matrix_parameter_pairing t (r • a) : ℚ) • exists_torsion_scalar_translate Ω r t := by
  obtain ⟨l, hl⟩ := mem_lattice_range_iff.1 ha
  have := phase_translate_comp 1 (geometric_differential t) (geometric_differential (lattice_pair_index_1 l))
    (theta_value_1 Ω)
  rw [reindex_lattice_embedding, h_mem_2487.theta_parity_transformation, ← reindex_lattice_embedding,
    period_operator_smul, ← complex_phase_eq_neg_one_pow, add_comm, ← reindex_add,
    pairing_geometric_differential, auxiliary_substitution_skew_1] at this
  rw [torsion_translate_scaling, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, exists_torsion_scalar_translate] at e ⊢
  rw [Rat.cast_add, complex_phase_add, show (((lattice_pair_index_1 l).1 ⬝ᵥ (lattice_pair_index_1 l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [lattice_pair_index_1, dotProduct], mul_right_comm, e, mul_right_comm, ← complex_phase_add]
  congr 2
  push_cast
  ring

private theorem translate_phase_commutation (h_mem_2487 : is_period_matrix Ω) (hr : Even r)
    (ha : a ∈ prime_matrix_lattice _) (t : matrix_parameter_space (Fin g)) :
    stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential a) (exists_torsion_scalar_translate Ω r t) = complex_phase
      ((2 * (r * matrix_parameter_pairing t a : ℚ) : ℝ) : ℂ) • exists_torsion_scalar_translate Ω r t := by
  rw [torsion_translate_pairing_formula h_mem_2487 (nsmul_mem ha r), substitution_smul_right]
  obtain ⟨l, rfl⟩ := mem_lattice_range_iff.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (complex_phase_eq_of_even_shift_1 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((lattice_pair_index_1 l).1 ⬝ᵥ (lattice_pair_index_1 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [lattice_pair_index_1, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace ComplexTorusAction

theorem period_condition_torsion_translate (hr : Even r) (ht : subgroup_level_condition X.lattice r t) :
    period_function_condition_1 X.Ω X.lattice (r ^ 2) (exists_torsion_scalar_translate X.Ω r t) := by
  have := differentiable_germ_smul (X.exi_130.period_matrix_level_one.stable_of_integral_pairing X.exi_130
    (geometric_differential t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [translate_phase_commutation X.exi_130 hr (X.le hl), hz, complex_phase_eq_of_even_shift_1 (t := 0) z (by simp)]
  simp [complex_phase]

private theorem scaled_lattice_action_eq_self (r₀ : r ≠ 0) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    stable_of_integral_pairing 1 (((r * k : ℕ) : ℝ) • period_lattice_vector l) G = G := eq_of_precomp_smul_eq r₀ (by
  rw [← h.2 _ (X.exponent _ (lattice_pair_index_mem l)), differential_scaling, smul_smul, reindex_nsmul_1,
    reindex_lattice_embedding])

theorem exists_even_period_witnesses (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : paired_residue_indices (Fin g) (r * k) → ℂ, (∀ b, ¬ subgroup_level_condition X.lattice r (matrix_parameter_of_residues b) →
      c b = 0) ∧
      F = ∑ b, c b • exists_torsion_scalar_translate X.Ω r (matrix_parameter_of_residues b) ∧ ∀ b,
        ∃ u : paired_residue_indices (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        exists_torsion_scalar_translate X.Ω r (matrix_parameter_of_residues b) = ∑ l,
          complex_phase (u l) • stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential (k • matrix_parameter_of_residues l)) F := by
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using period_function_eq_smul_theta X.exi_130 (hr.mul_right k) hG (scaled_lattice_action_eq_self r₀ h)
  have card : Fintype.card (paired_residue_indices (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : paired_residue_indices (Fin g) (r * k)) :
    r • k • matrix_parameter_of_residues l = lattice_pair_index_1 (integer_series_to_laurent l) := geometric_differential_injective_1 (by
    rw [smul_smul, reindex_nsmul_1, differential_of_residues,
      residue_vector_eq_inv_smul_period, smul_inv_smul₀ (NeZero.ne _), reindex_lattice_embedding])
  have part (b) :
    ∃ u : paired_residue_indices (Fin g) (r * k) → ℚ, c b • exists_torsion_scalar_translate X.Ω r (matrix_parameter_of_residues b) =
      ∑ l, complex_phase (u l) • stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential (k • matrix_parameter_of_residues l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * matrix_parameter_pairing (matrix_parameter_of_residues b) (lattice_pair_index_1 (integer_series_to_laurent l)) +
      ((integer_series_to_laurent l).1 ⬝ᵥ (integer_series_to_laurent l).2 : ℤ), funext fun x =>
      (differential_of_residues b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [residue_action_on_period_function, period_translate, differential_scaling, vector, ← reindex_lattice_embedding,
      ← differential_of_residues, pairing_geometric_differential, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, complex_phase_add, Rat.cast_intCast, complex_phase_eq_neg_one_pow, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : exists_torsion_scalar_translate X.Ω r (matrix_parameter_of_residues b) ∈ theta_function_space X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.base_estimate_of_norm_transform X.exi_130 fun y hy => by
        obtain ⟨z, hz⟩ := NumberFieldEmbeddings_1.exists_integer_substitution (lattice_pair_index_mem (integer_series_to_laurent a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, auxiliary_substitution_nsmul_left r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      integer_of_phase_two_mul_eq_one (smul_left_injective ℂ (torsion_translate_ne_zero X.exi_130 r₀
      (matrix_parameter_of_residues b))
      (((translate_phase_commutation X.exi_130 hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (sum_residue_action (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, exists_torsion_scalar_translate,
      differential_of_residues, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem eq_zero_of_lattice_vanishing_1 (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (geometric_differential a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      Wei_100.adjoint_orbit_denominator_bound (k := 1) ⟨by simpa using hG, by simpa using scaled_lattice_action_eq_self r₀ h⟩
      X.exi_130 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • lattice_pair_index_1 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, nsmul_inv_smul r₀, nsmul_inv_smul m₀]
      exact X.exponent _ (lattice_pair_index_mem l))
    beta_reduce at this
    rw [← reindex_nsmul_1, nsmul_inv_smul r₀, reindex_smul_1, reindex_lattice_embedding, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end ComplexTorusAction

end NumberFieldEmbeddings_1

end
