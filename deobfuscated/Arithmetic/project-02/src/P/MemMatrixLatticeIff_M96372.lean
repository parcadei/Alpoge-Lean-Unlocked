import P.MemPeriodLatticeIffExistsVector_M46002
import P.ExistsBoundedCounterexampleCondition_M82821
import P.PrimeLatticeSmulTransfer_M87371
import P.IntegralExtensionMap_M04867

section

section
open ExplicitBounds_1.SchemeDifferential_1
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : matrix_parameter_space (Fin g) → k}

theorem theta_coordinates_period_shift (h : EvenMatrixThetaRelations r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : matrix_parameter_space (Fin g)) {l} (hl : l ∈ prime_matrix_lattice (Fin g)) :
    residue_matrix_weight m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + matrix_parameter_pairing a l)) • residue_matrix_weight m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * matrix_parameter_bilinear_form _ (matrix_parameter_of_residues b) l = z := by
    obtain ⟨w, rfl⟩ := mem_matrix_lattice_iff_2.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, smul_matrix_parameter_of_residues m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← matrix_pairing_eq_sum, matrix_parameter_pairing, integral_matrix_parameter, dotProduct]⟩
  rw [Pi.smul_apply, residue_matrix_weight, residue_matrix_weight, smul_add, add_right_comm,
    h.eve_101 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← character_two_mul_1 h z, ← h.add,
    ← hz]
  congr 2
  simp only [matrix_pairing_eq_sum, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem translate_product_of_smul {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : ProjectiveAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, eval_bihomogeneous_smul_left h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev rational_period_group : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem mem_integer_image_iff_1 {t : ℚ} : t ∈ rational_period_group ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem mem_matrix_lattice_iff {a : matrix_parameter_space (Fin g)} :
    a ∈ prime_matrix_lattice (Fin g) ↔ (∀ i, a.1 i ∈ rational_period_group) ∧ ∀ i, a.2 i ∈ rational_period_group := by
  simp only [prime_matrix_lattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem dot_product_mem {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ rational_period_group) (wed_100 : ∀ i,
    v i ∈ rational_period_group) : u ⬝ᵥ v ∈ rational_period_group :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := mem_integer_image_iff_1.1 (hu i)
    obtain ⟨y, hy⟩ := mem_integer_image_iff_1.1 (wed_100 i)
    exact mem_integer_image_iff_1.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem pairing_lattice_mem {a b : matrix_parameter_space (Fin g)} (ha : a ∈ prime_matrix_lattice
    (Fin g))
    (hb : b ∈ prime_matrix_lattice (Fin g)) : matrix_parameter_pairing a b ∈ rational_period_group :=
  sub_mem (dot_product_mem (mem_matrix_lattice_iff.1 ha).1
    (mem_matrix_lattice_iff.1 hb).2) (dot_product_mem
    (mem_matrix_lattice_iff.1 ha).2 (mem_matrix_lattice_iff.1 hb).1)

private theorem mem_lattice_of_pairing {a : matrix_parameter_space (Fin g)} (h : ∀ w ∈ prime_matrix_lattice
    (Fin g), matrix_parameter_pairing w a ∈ rational_period_group) : a ∈ prime_matrix_lattice (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ rational_period_group := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine mem_matrix_lattice_iff.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [matrix_parameter_pairing] using h (0, Pi.single i 1) (mem_matrix_lattice_iff.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [matrix_parameter_pairing] using h (Pi.single i 1, 0) (mem_matrix_lattice_iff.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem matrix_pairing_smul_left (t : ℚ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing (t • a) b = t * matrix_parameter_pairing a b := by
  simp [matrix_parameter_pairing, mul_sub]

private theorem matrix_pairing_smul_right_1 (t : ℚ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing a (t • b) = t * matrix_parameter_pairing a b := by
  simp [matrix_parameter_pairing, mul_sub]

private theorem pairing_add_left_1 (a a' b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing (a + a') b = matrix_parameter_pairing a b + matrix_parameter_pairing a' b := by
  simp only [matrix_parameter_pairing, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem pairing_skew (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing a b = -matrix_parameter_pairing b a := by
  simp only [matrix_parameter_pairing, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem pairing_zero_left (b : matrix_parameter_space (Fin g)) : matrix_parameter_pairing 0 b = 0 := by
  simp [matrix_parameter_pairing]

private theorem sub_residue_parameter_mem_lattice {M : ℕ} (hM : M ≠ 0) {u : matrix_parameter_space (Fin g)}
    (hu : M • u ∈ prime_matrix_lattice (Fin g)) :
    ∃ b : paired_residue_indices (Fin g) M, u - matrix_parameter_of_residues b ∈ prime_matrix_lattice (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ rational_period_group → ∃ j : Fin M, t - (j : ℚ) / M ∈ rational_period_group :=
    fun t ht => by
    obtain ⟨z, hz⟩ := mem_integer_image_iff_1.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, mem_integer_image_iff_1.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((mem_matrix_lattice_iff.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((mem_matrix_lattice_iff.1 hu).2 i)
  exact ⟨(b₁, b₂), mem_matrix_lattice_iff.2 ⟨h₁, h₂⟩⟩

section
variable (h : EvenMatrixThetaRelations r e θ)
include h

private theorem character_zero : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem character_mul_neg (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, character_zero h]

private theorem character_ne_zero (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (character_mul_neg h t)

private theorem character_nat_mul_1 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [character_zero h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem character_int_mul_eq_one_iff_1 (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← character_nat_mul_1 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := character_mul_neg h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem character_two_mul {t : ℚ} (ht : t ∈ rational_period_group) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := mem_integer_image_iff_1.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, character_int_mul_eq_one_iff_1 h, this, one_pow]

private theorem mem_of_character_double (he : rational_coordinate_condition_2 e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ rational_period_group)
    (h₁ : e (2 * t) = 1) : t ∈ rational_period_group := by
  obtain ⟨z, hz⟩ := mem_integer_image_iff_1.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, character_int_mul_eq_one_iff_1 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact mem_integer_image_iff_1.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem mem_lattice_of_weight_eq (h₀ : (r : k) ≠ 0)
    (hs : matrix_parameter_function_condition r θ) (he : rational_coordinate_condition_2 e) {a : matrix_parameter_space (Fin g)}
    (ha : r • a ∈ prime_matrix_lattice (Fin g)) {c : k}
      (hc : residue_matrix_weight (r ^ 2) e θ a = c • residue_matrix_weight (r ^ 2) e θ 0) :
    a ∈ prime_matrix_lattice (Fin g) := by
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 tendsto_inv_pow_at_top_zero
  have hl : r ^ 2 • a ∈ prime_matrix_lattice (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ prime_matrix_lattice (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * matrix_parameter_pairing u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, evr_100, blm_100⟩ := hs u
    obtain ⟨b, hb⟩ := sub_residue_parameter_mem_lattice (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem evr_100 r))
    have p1 := h.eve_101 (matrix_parameter_of_residues b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (matrix_parameter_of_residues b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ blm_100)
    have projection_eq_of_bracket_eq_zero := congrFun hc b
    simp only [residue_matrix_weight, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at projection_eq_of_bracket_eq_zero
    rw [add_comm, h.eve_101 _ _ hl, pairing_skew _ 0, pairing_zero_left, neg_zero,
      character_zero h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at projection_eq_of_bracket_eq_zero
    have transpose_mul_form_eq_form_mul : matrix_parameter_pairing β (r ^ 2 • a) ∈ rational_period_group := by
      have := pairing_lattice_mem evr_100 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, matrix_pairing_smul_left, ← matrix_pairing_smul_right_1,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have closed_pair_orbit_bound := character_two_mul h (sub_mem (pairing_lattice_mem hb hl) transpose_mul_form_eq_form_mul)
    have mul_vec_mem : matrix_parameter_pairing u (r ^ 2 • a) = matrix_parameter_pairing (matrix_parameter_of_residues b) (r ^ 2 • a) +
        (matrix_parameter_pairing (u + β - matrix_parameter_of_residues b) (r ^ 2 • a) - matrix_parameter_pairing β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← pairing_add_left_1, add_sub_cancel, pairing_add_left_1,
        add_sub_cancel_right]
    rw [mul_vec_mem, mul_add, h.add, closed_pair_orbit_bound, mul_one, ← projection_eq_of_bracket_eq_zero, h.add, two_mul, h.add]
    ring
  have com_109 := key 0 (by simp)
  rw [pairing_zero_left, mul_zero, character_zero h, mul_one] at com_109
  refine mem_lattice_of_pairing fun w hw =>
    mem_of_character_double h he h₀ ?_ ?_
  · rw [← matrix_pairing_smul_right_1, Nat.cast_smul_eq_nsmul]
    exact pairing_lattice_mem hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← com_109, mul_eq_left₀ (character_ne_zero h _), matrix_pairing_smul_left,
      ← Nat.cast_smul_eq_nsmul ℚ, matrix_pairing_smul_right_1, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem proportional_add_of_proportional {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : ProjectiveAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, translate_product_of_smul h e]
  ring

theorem residue_weight_proportional (h : EvenMatrixThetaRelations r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : matrix_parameter_function_condition r θ) (he : rational_coordinate_condition_2 e)
    {a : matrix_parameter_space (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ prime_matrix_lattice (Fin g))
      {c : k}
    (hc : residue_matrix_weight (r ^ 2) e θ a = c • residue_matrix_weight (r ^ 2) e θ 0) :
      a ∈ prime_matrix_lattice (Fin g) := by
  have L := projective_addition_law_of_theta h hr.two_le h₀ hs
  have eve_101 := fun a l hl => theta_coordinates_period_shift h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => mem_lattice_of_weight_eq h h₀ hs he
    (a := a) ha (c := c) hc
  generalize residue_matrix_weight (r ^ 2) e θ = x at L eve_101 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => proportional_add_of_proportional L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := translate_product_of_smul L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have shifted_commutator_sandwich_eq_zero := q w w
    have mul_106 := q w (y - w)
    rw [e1, sub_self] at shifted_commutator_sandwich_eq_zero
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at mul_106
    rw [shifted_commutator_sandwich_eq_zero, mul_106]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (eve_101 0 _ ha))
  rw [div_self z0, one_pow, mul_one, pairing_zero_left, add_zero] at K1
  have four : r ^ 4 • a ∈ prime_matrix_lattice (Fin g) :=
    mem_lattice_of_pairing fun l hl => mem_of_character_double h he hm (by
    rw [← matrix_pairing_smul_right_1, Nat.cast_smul_eq_nsmul, smul_comm]
    exact pairing_lattice_mem hl (nsmul_mem ha _)) (by
    have shifted_commutator_sandwich_eq_zero := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (eve_101 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (character_ne_zero h _), ← exists_uniform_valuation_bound_of_is_algebraic,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, matrix_pairing_smul_left, ← Nat.cast_smul_eq_nsmul ℚ,
        matrix_pairing_smul_right_1, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at shifted_commutator_sandwich_eq_zero
    have mul_106 := eve_101 a l hl
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := eve_101 0 l hl
    have scaled_product_le_scaled_sq := hC 0
    rw [add_zero] at scaled_product_le_scaled_sq
    rw [zero_add, pairing_zero_left, add_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [hC, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, smul_smul, smul_smul, shifted_commutator_sandwich_eq_zero, mul_add, h.add, pairing_skew a] at mul_106
    have connected_invariant_open_comparison : e ((r ^ 2 : ℕ) ^ 2 * matrix_parameter_pairing l a) = e ((r ^ 2 : ℕ) ^ 2 * -matrix_parameter_pairing l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (character_ne_zero h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ mul_106)
    have card_orthogonal_set_le := character_mul_neg h ((r ^ 2 : ℕ) ^ 2 * matrix_parameter_pairing l a)
    rw [← mul_neg, ← connected_invariant_open_comparison, ← h.add] at card_orthogonal_set_le
    rw [← card_orthogonal_set_le, ← Nat.cast_smul_eq_nsmul ℚ, matrix_pairing_smul_right_1]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ prime_matrix_lattice (Fin g) → a ∈ prime_matrix_lattice (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}

theorem theta_relation_of_lattice_multiple {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : matrix_parameter_space (Fin g) → k} (h : EvenMatrixThetaRelations r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : matrix_parameter_function_condition r θ) (he : rational_coordinate_condition_2 E)
      {a : matrix_parameter_space (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ prime_matrix_lattice _) {c : k}
    (hc : residue_matrix_weight (r ^ 2) E θ a = c • residue_matrix_weight (r ^ 2) E θ 0) : a ∈ prime_matrix_lattice _ :=
  residue_weight_proportional h hr h₀ hs he hm ha hc

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

section

section
open ExplicitBounds_1.torsion_conjecture
open Matrix Module

noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : matrix_parameter_space n →
    k}

theorem residue_weight_translate (h : EvenMatrixThetaRelations 2 E θ) (a : matrix_parameter_space n) {l}
    (hl : l ∈ prime_matrix_lattice n) :
    residue_matrix_weight 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + matrix_parameter_pairing a l)) • residue_matrix_weight 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * matrix_parameter_bilinear_form _ (matrix_parameter_of_residues b) l = z := by
    obtain ⟨w, rfl⟩ := mem_matrix_lattice_iff_2.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      smul_matrix_parameter_of_residues four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← matrix_pairing_eq_sum, matrix_parameter_pairing, integral_matrix_parameter, dotProduct]⟩
  rw [Pi.smul_apply, residue_matrix_weight, residue_matrix_weight, smul_add, add_right_comm,
    h.eve_101 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← character_two_mul_1 h z, ← h.add,
    ← hz]
  congr 2
  simp only [matrix_pairing_eq_sum, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem exists_nsmul_mem_matrix_lattice (a : matrix_parameter_space n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ prime_matrix_lattice n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      mem_prime_matrix_lattice_iff_1.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {e : rational_alg_closure →+* ℂ} {ε : ℚ → rational_alg_closure}

theorem exists_scalar_galois_residue_weight {n : Type} [Fintype n] [DecidableEq n]
    {L : padic_galois_group} [NumberField L] (Y : AlgebraicThetaData L e ε n) {τ : number_field_extension_data_1 L}
    (f : quotient_action_bound Y.Φ τ (2 * 4 ^ 2)) {a a' : matrix_parameter_space n} (u : Y.Φ τ a = a') :
    ∃ c : rational_alg_closure, ∀ b, τ.1 (residue_matrix_weight 4 ε Y.θ a b) = c * residue_matrix_weight 4 ε Y.θ a' b := by
  have h := Y.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_matrix_lattice a
  obtain ⟨U, u₁, finite_index_system_data, u₃⟩ := lattice_congruence_of_quotient_action Y.measure_estimate_of_continuous_graph τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ prime_matrix_lattice n :=
    prime_lattice_smul_transfer (dvd_mul_left _ _) hm
  have w := residue_weight_translate h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((finite_index_system_data a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := nsmul_residue_mem_lattice four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_translation h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • matrix_parameter_of_residues b ∈ prime_matrix_lattice n :=
    prime_lattice_smul_transfer ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ prime_matrix_lattice n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [residue_matrix_weight, residue_matrix_weight, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.eve_101 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (matrix_parameter_pairing (matrix_parameter_of_residues b) _)), ← y₃, ← h.add]
  congr 2
  simp only [matrix_pairing_eq_sum, map_add, LinearMap.add_apply]
  linear_combination matrix_pairing_skew y (4 • U a)

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open ExplicitBounds_1.SchemeDifferential_1
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : matrix_parameter_space (Fin g) → k}
  {φ : AddMonoid.End (matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g))} (h : QuarticThetaRelations E θ)
    (t : (2 : k) ≠ 0) (s : matrix_parameter_function_condition 2 θ) (r : rational_coordinate_condition_2 E)
include h t s r

theorem residue_weight_injective_mod_lattice (z : (N : k) ≠ 0) {b b' : matrix_parameter_space (Fin g)}
    (o : N • ((b : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g)) - b') = 0) {c : k}
    (e : residue_matrix_weight 4 E θ b = c • residue_matrix_weight 4 E θ b') :
      (b : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    proportional_add_of_proportional (projective_addition_law_of_theta h.affine_map_intertwines le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (theta_relation_of_lattice_multiple h.affine_map_intertwines Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

end
