import P.TranslatedFrame_M82912
import P.ExistsLatticePreimageOfIntegralPairing_M65890

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g k m n : ℕ} {L : AddSubgroup (auxiliary_index_type (Fin g))} {a a' a'' b b' l t : auxiliary_index_type (Fin g)}

theorem reindex_add (a b : auxiliary_index_type (Fin g)) : chain_of_injective_reindexing (a + b) = chain_of_injective_reindexing a + chain_of_injective_reindexing b := by ext <;> simp [chain_of_injective_reindexing]

theorem indexing_zero : chain_of_injective_reindexing (0 : auxiliary_index_type (Fin g)) = 0 := by ext <;> simp [chain_of_injective_reindexing]

theorem reindex_smul_1 (c : ℚ) (a : auxiliary_index_type (Fin g)) : chain_of_injective_reindexing (c • a) = (c : ℝ) • chain_of_injective_reindexing a := by ext <;> simp [chain_of_injective_reindexing]

theorem reindex_nsmul_1 (c : ℕ) (a : auxiliary_index_type (Fin g)) : chain_of_injective_reindexing (c • a) = (c : ℝ) • chain_of_injective_reindexing a := by ext <;> simp [chain_of_injective_reindexing]

theorem coordinate_slice_range_eq (b : FiniteRelationWitnesses (Fin g) m) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]

theorem sym_reindex_eq_substitution (a b : auxiliary_index_type (Fin g)) : sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) = auxiliary_polynomial_substitution_1 a b := by simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]

theorem substitution_add_left (a a' b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (a + a') b = auxiliary_polynomial_substitution_1 a b + auxiliary_polynomial_substitution_1 a' b := by simp [auxiliary_polynomial_substitution_1]; ring

theorem substitution_add_right (a b b' : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a (b + b') = auxiliary_polynomial_substitution_1 a b + auxiliary_polynomial_substitution_1 a b' := by simp [auxiliary_polynomial_substitution_1]; ring

theorem substitution_smul_left (c : ℚ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (c • a) b = c * auxiliary_polynomial_substitution_1 a b := by simp [auxiliary_polynomial_substitution_1]; ring

theorem auxiliary_substitution_smul_right (c : ℚ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a (c • b) = c * auxiliary_polynomial_substitution_1 a b := by simp [auxiliary_polynomial_substitution_1]; ring

theorem auxiliary_substitution_nsmul_left (c : ℕ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (c • a) b = c * auxiliary_polynomial_substitution_1 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, substitution_smul_left]

theorem substitution_smul_right (c : ℕ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a (c • b) = c * auxiliary_polynomial_substitution_1 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, auxiliary_substitution_smul_right]

theorem auxiliary_substitution_skew_1 (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a b = -auxiliary_polynomial_substitution_1 b a := by simp [auxiliary_polynomial_substitution_1, dotProduct_comm]

theorem nsmul_inv_smul (n₀ : n ≠ 0) (a : auxiliary_index_type (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def lattice_pair_index_1 (l : (Fin g → ℤ) × (Fin g → ℤ)) : auxiliary_index_type (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem reindex_lattice_embedding (l : (Fin g → ℤ) × (Fin g → ℤ)) : chain_of_injective_reindexing (lattice_pair_index_1 l) = exists_kernel_vector_or_bounded_multiplier l := by
  ext <;> simp [chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier, lattice_pair_index_1]

theorem mem_lattice_range_iff : a ∈ NondegenerateAdjointRepresentation (Fin g) ↔ ∃ l, a = lattice_pair_index_1 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [lattice_pair_index_1, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [lattice_pair_index_1]⟩, fun i _ => ⟨l.2 i, by simp [lattice_pair_index_1]⟩⟩

theorem lattice_pair_index_mem (l : (Fin g → ℤ) × (Fin g → ℤ)) : lattice_pair_index_1 l ∈ NondegenerateAdjointRepresentation (Fin g) :=
  mem_lattice_range_iff.2 ⟨l, rfl⟩

theorem geometric_differential_injective_1 : Function.Injective (chain_of_injective_reindexing : auxiliary_index_type (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem exists_integer_substitution (ha : a ∈ NondegenerateAdjointRepresentation (Fin g)) (hb : b ∈ NondegenerateAdjointRepresentation (Fin g)) : ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z := by
  obtain ⟨l, rfl⟩ := mem_lattice_range_iff.1 ha
  obtain ⟨l', rfl⟩ := mem_lattice_range_iff.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [auxiliary_polynomial_substitution_1, lattice_pair_index_1, dotProduct]⟩

theorem mem_of_integral_substitutions (h : ∀ l ∈ NondegenerateAdjointRepresentation (Fin g), ∃ z : ℤ, auxiliary_polynomial_substitution_1 l a = z) : a ∈ NondegenerateAdjointRepresentation (Fin g) := by
  obtain ⟨l, e⟩ := exists_lattice_preimage_of_integral_pairings (x := chain_of_injective_reindexing a) fun l => (h _ (lattice_pair_index_mem l)).imp fun z hz => by
    rw [← reindex_lattice_embedding, sym_reindex_eq_substitution, hz, Rat.cast_intCast]
  exact mem_lattice_range_iff.2 ⟨l, geometric_differential_injective_1 (by rw [e, reindex_lattice_embedding])⟩

theorem exists_preimage_of_nsmul_kernel {x : V (Fin g)} (h : IsRat x) : ∃ a, chain_of_injective_reindexing a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • lattice_pair_index_1 l, by
    rw [reindex_smul_1, reindex_lattice_embedding, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem exists_nonzero_multiple_mem (a : auxiliary_index_type (Fin g)) : ∃ n ≠ 0, n • a ∈ NondegenerateAdjointRepresentation (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem smul_mem_of_dvd_1 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace TranslatedFrame
variable {u v : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ L)}

theorem add (h : TranslatedFrame u n a a') (h' : TranslatedFrame u n b b') : TranslatedFrame u n (a + b) (a' + b') := by
  rw [TranslatedFrame, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem local_data_add_nsmul (h : TranslatedFrame u n a a') (c : ℕ) : TranslatedFrame u n (c • a) (c • a') := by
  rw [TranslatedFrame, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem filtration_fiber_inv_pow_smul (h : TranslatedFrame u (n * m) a a') : TranslatedFrame u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [TranslatedFrame, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : TranslatedFrame u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : TranslatedFrame u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [nsmul_inv_smul (right_ne_zero_of_mul n₀)] using h.filtration_fiber_inv_pow_smul.local_data_add_nsmul c

theorem difference_mem_of_theta_approx (h : TranslatedFrame u n a a') (h' : TranslatedFrame u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, nsmul_inv_smul n₀, nsmul_inv_smul n₀, add_neg_cancel_left]⟩

theorem nsmul_mem_of_mem_kernel (h : TranslatedFrame u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).local_data_add_nsmul m
  rw [TranslatedFrame, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem cancel_nonzero_differentiable_factor (h : TranslatedFrame (v * u) n a a'') (h' : TranslatedFrame u n a a') : TranslatedFrame v n a' a'' := by
  rw [TranslatedFrame, ← h', ← h]
  rfl

end TranslatedFrame

namespace ComplexTorusAction
variable {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ}

variable (X) in
theorem exists_smul_mem_bounded_closure (a : auxiliary_index_type (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := exists_nonzero_multiple_mem a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem exists_integer_substitution (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z :=
  NumberFieldEmbeddings_1.exists_integer_substitution (X.le ha) (X.le hb)

theorem exists_finite_congruence_representatives_1 (σ : Γ) (n₀ : n ≠ 0) (a : auxiliary_index_type (Fin g)) : ∃ a', TranslatedFrame (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : auxiliary_index_type (Fin g)))
  exact ⟨n • y, by rw [TranslatedFrame, smul_comm, nsmul_inv_smul n₀, hy]⟩

theorem TranslatedFrame.integral_condition_of_dvd {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : TranslatedFrame (X.action σ) n a a') : TranslatedFrame (X.action σ) m a a' :=
  h.mono n₀ hm

theorem translated_frame_inv (h : TranslatedFrame (X.action σ) n a a') : TranslatedFrame (X.action σ⁻¹) n a' a :=
  TranslatedFrame.cancel_nonzero_differentiable_factor (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem exists_translated_frame_preserving_torsion (σ : Γ) (n₀ : n ≠ 0) (a' : auxiliary_index_type (Fin g)) :
    ∃ a, TranslatedFrame (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (exists_finite_congruence_representatives_1 σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using translated_frame_inv h, fun _ => h.nsmul_mem_of_mem_kernel n₀⟩

theorem ex_auxiliary_substitution_congr {b b' : auxiliary_index_type (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : TranslatedFrame (X.action σ) (2 * n) a a') (h' : TranslatedFrame (X.action σ) (2 * n) b b') :
    σ.1 (ex (auxiliary_polynomial_substitution_1 a b : ℚ)) = ex (auxiliary_polynomial_substitution_1 a' b' : ℚ) := by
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
  refine AdjointGeneratingTriple.ex_eq_of_sub_even (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [auxiliary_substitution_nsmul_left] at h₁
  rw [substitution_smul_right] at h₂
  simp only [substitution_add_left, substitution_add_right, auxiliary_substitution_nsmul_left, substitution_smul_right, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end ComplexTorusAction

end NumberFieldEmbeddings_1
