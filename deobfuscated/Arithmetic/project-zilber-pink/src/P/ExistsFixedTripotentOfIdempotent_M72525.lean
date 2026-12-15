import P.EqZeroOfForallPowDvd_M35081

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
open MvPowerSeries

theorem nat_cast_unit_of_prime_not_dvd {B : Type} [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) {p m : ℕ} (hp : p.Prime) (d : z ∣ p)
    (c : ¬ p ∣ m) : IsUnit (m : B) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 c)).intCast (R := B)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (is_unit_of_adic_congruence h (x := b * m) isUnit_one (by rw [← e, sub_add_cancel_right, dvd_neg]; exact d.mul_left a))
variable {p : ℕ} {e : Loc p}
theorem not_unit_iff_prime_dvd (wt : automorphic_norm_condition_1) (c : e.W) : ¬ IsUnit c ↔ (p : e.W) ∣ c := by
  obtain ⟨-, h, q⟩ := (wt.2 p e).1
  rw [show (⟨e.ϖ.1, h⟩ : e.W) = p from Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)] at q
  rw [← Ideal.mem_span_singleton, ← q]; rfl
theorem mem_weight_of_fixed_of_mem_weight (wt : automorphic_norm_condition_1) (c : e.W) (h : ¬ (p : e.W) ∣ c) : IsUnit c := not_not.1 (mt (not_unit_iff_prime_dvd wt c).1 h)
variable (r : BoundedProductRing e) {d j : ℕ} {y : r.O}
def eva_110 (d : ℕ) : r.O := p * r.τ⁻¹.1 ^ d
theorem eval_det_shift_mul_pow (d k : ℕ) : eva_110 r (d + k) * r.τ.1 ^ k = eva_110 r d := by
  rw [eva_110, eva_110, pow_add, mul_assoc, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem up (d : ℕ) : eva_110 r d * r.τ.1 ^ d = p := by rw [eva_110, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem exists_rational_intertwiner_of_weight_vanishing (d : ℕ) : ∃ θ : BasePointFreeForms 1 (BasePointFreeForms 1 e.W) →+* r.O, (∀ s F, θ (C s + X 0 * F) = r.ι s + eva_110 r d * θ F) ∧ r.A d = θ.range :=
  let ⟨θ, a, b, c⟩ := r.mem d; ⟨θ, fun s F => by rw [map_add, map_mul, b, ← a]; rfl, c⟩
theorem generator_mem_piece (d : ℕ) (s) : r.ι s ∈ r.A d := let ⟨_, a, b⟩ := exists_rational_intertwiner_of_weight_vanishing r d; b ▸ ⟨_, (a s 0).trans (by simp)⟩
theorem eval_det_mul_det_mem (d : ℕ) : eva_110 r d ∈ r.A d := let ⟨_, a, b⟩ := exists_rational_intertwiner_of_weight_vanishing r d; b ▸ ⟨_, (a 0 1).trans (by simp)⟩
theorem tau_pow_mem (d k : ℕ) : r.τ.1 ^ k ∈ r.A d := pow_mem (r.exists_uniform_valuation_bound_of_is_algebraic.2.2 ▸ generator_mem_piece r d _) k
theorem differential_elimination_bound (h : y ∈ r.A d) : ∃ s, ∃ y' ∈ r.A d, y = r.ι s + eva_110 r d * y' := by
  obtain ⟨θ, a, b⟩ := exists_rational_intertwiner_of_weight_vanishing r d
  rw [b] at h ⊢
  obtain ⟨F, rfl⟩ := h
  obtain ⟨F', q⟩ := exists_hypersurface_presentation F
  exact ⟨_, _, ⟨F', rfl⟩, (congrArg θ q).trans (a _ _)⟩
theorem mem_of_recursive_expansion (T : Set r.O) (h : ∀ y ∈ T, ∃ s, ∃ y' ∈ T, y = r.ι s + eva_110 r d * y') (m : y ∈ T) : y ∈ r.A d := by
  obtain ⟨θ, a, b⟩ := exists_rational_intertwiner_of_weight_vanishing r d
  choose s n hn q using h
  let mem_succ_of_bounded_iteration : T → T := fun y => ⟨n y y.2, hn y y.2⟩
  let F : T → BasePointFreeForms 1 (BasePointFreeForms 1 e.W) := fun y m => s _ (mem_succ_of_bounded_iteration^[m 0] y).2
  have cf : ∀ y k, coeff (Finsupp.single 0 k) (F y) = s _ (mem_succ_of_bounded_iteration^[k] y).2 := fun y k =>
    congrArg (fun k => s _ (mem_succ_of_bounded_iteration^[k] y).2) (Finsupp.single_eq_same (a := (0 : Fin 1)) (b := k))
  have upper_half_plane_twist : ∀ y, F y = C (s _ y.2) + X 0 * F (mem_succ_of_bounded_iteration y) := fun y => MvPowerSeries.ext fun m => by
    rw [show m = Finsupp.single 0 (m 0) from Finsupp.unique_single m, cf]
    rcases m 0 with _ | k
    · simp
    · rw [shift, cf]; rfl
  exact b ▸ ⟨F ⟨y, m⟩, (sub_eq_zero.1 (eq_zero_of_recursive_divisibility r.matrix_bound_of_embedding_weights.1.2 (fun y : T => y.1 - θ (F y)) (fun y => ⟨r.τ⁻¹.1 ^ d, mem_succ_of_bounded_iteration y, by
    have := q _ y.2
    rw [upper_half_plane_twist y, a]
    linear_combination (norm := (rw [eva_110]; ring1)) this⟩) ⟨y, m⟩)).symm⟩
theorem mono : Monotone r.A := fun d d' l y => mem_of_recursive_expansion r (r.A d) fun y h => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, y', a, b⟩ := differential_elimination_bound r h
  exact ⟨s, _, mul_mem (tau_pow_mem r d k) a, by rw [← mul_assoc, eval_det_shift_mul_pow, b]⟩
include r in
theorem exists_etale_algebra_of_polynomials (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (B : Type) [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) (f : BasePointFreeForms 1 e.W →+* B) :
    ∃ g : BasePointFreeForms 1 (BasePointFreeForms 1 e.W) →+* B, ∀ s F, g (C s + X 0 * F) = f s + z * g F := by
  have a := zero_free_polydisc_iff_ring_bifiltration p 1 e.W e.valuation_ring_endomorphism e.v.hp.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.2.1
  obtain ⟨g, ⟨b, c⟩, -⟩ := (zero_free_polydisc_iff_ring_bifiltration p 1 _ r.φ₁ e.v.hp.1 a.2.2.1 (a.2.1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1)).2.2.2.2.1 B _ h f (fun _ => z)
    fun _ => Ideal.mem_span_singleton_self z
  exact ⟨g, fun s F => by rw [map_add, map_mul, c, ← b]; rfl⟩
theorem exists_preimage_of_mem_degree_zero (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (h : y ∈ r.A 0) : ∃ s, y = r.ι s := by
  obtain ⟨θ, a, b⟩ := exists_rational_intertwiner_of_weight_vanishing r 0
  obtain ⟨g, c⟩ := exists_etale_algebra_of_polynomials r zero_free_polydisc_iff_ring_bifiltration _ (zero_free_polydisc_iff_ring_bifiltration p 1 e.W e.valuation_ring_endomorphism e.v.hp.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.2.1).2.2.1.2 (RingHom.id _)
  obtain ⟨F, rfl⟩ := b.le h
  refine ⟨g F, sub_eq_zero.1 (eq_zero_of_recursive_divisibility r.matrix_bound_of_embedding_weights.1.2 (fun F => θ F - r.ι (g F)) (fun F => ?_) F)⟩
  obtain ⟨F', q⟩ := exists_hypersurface_presentation F
  exact ⟨1, F', by rw [q, a, c, map_add, map_mul, map_natCast, eva_110, RingHom.id_apply]; ring⟩
theorem isa_101 (d : ℕ) : IsAdicComplete (Ideal.span {(⟨eva_110 r d, eval_det_mul_det_mem r d⟩ : r.A d)}) (r.A d) where
  haus' x h := Subtype.ext (eq_zero_of_forall_pow_dvd r.matrix_bound_of_embedding_weights.1.2 fun n => (pow_dvd_pow_of_dvd (Dvd.intro _ rfl : (p : r.O) ∣ eva_110 r d) n).trans (by
    simpa using map_dvd (r.A d).subtype ((finrank_add_inf_le n x 0).1 (h n))))
  toIsPrecomplete := by
    obtain ⟨θ, -, a, b⟩ := r.mem d
    letI := (θ.codRestrict (r.A d) fun F => b.ge ⟨F, rfl⟩).toAlgebra
    have sj : Function.Surjective (Algebra.linearMap (BasePointFreeForms 1 (BasePointFreeForms 1 e.W)) (r.A d)) := fun y => (b.le y.2).imp fun _ => Subtype.ext
    have := (IsPrecomplete.map_algebraMap_iff (S := r.A d)).2 ((AdicCompletion.of_surjective_iff (M := r.A d)
      (I := Ideal.span (Set.range (X : _ → BasePointFreeForms 1 (BasePointFreeForms 1 e.W))))).1 fun x => by
        obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective _ sj x
        obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective _ _ x
        exact ⟨_, rfl⟩)
    rwa [Set.range_unique, Ideal.map_span, Set.image_singleton, show algebraMap _ (r.A d) (X default) = ⟨eva_110 r d, eval_det_mul_det_mem r d⟩ from
      Subtype.ext a] at this
theorem is_unit_of_not_dvd_1 (h : ¬ (p : r.O) ∣ y) : IsUnit y := by
  obtain ⟨z, i, a, b⟩ := r.matrix_bound_of_embedding_weights.2.2.1.exists_inv (mt Ideal.mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (is_unit_of_adic_congruence r.matrix_bound_of_embedding_weights.1.2 (x := z * y) isUnit_one (by
    rw [← b, sub_add_cancel_left, dvd_neg]; exact Ideal.mem_span_singleton.1 a))
theorem exists_fixed_tripotent_of_idempotent (h : IsUnit y) : ¬ (p : r.O) ∣ y := fun d =>
  r.matrix_bound_of_embedding_weights.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.2 d) h)
theorem factorial_mem_prime_of_log_norm_bound (h : y ≠ 0) : ∃ a v, y = (p : r.O) ^ a * v ∧ ¬ (p : r.O) ∣ v :=
  ⟨_, FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd (by_contra fun n => h (eq_zero_of_forall_pow_dvd r.matrix_bound_of_embedding_weights.1.2 (FiniteMultiplicity.not_iff_forall.1 n)))⟩
theorem derivation_frame_base_change (h : y ≠ 0) : IsRegular y := let ⟨a, _, b, c⟩ := factorial_mem_prime_of_log_norm_bound r h; b ▸ (r.matrix_bound_of_embedding_weights.1.1.pow a).mul (is_unit_of_not_dvd_1 r c).isRegular
theorem prime_quotient_substitution_relations : IsDomain r.O :=
  have : Nontrivial r.O := ⟨1, 0, fun q => exists_fixed_tripotent_of_idempotent r isUnit_one (q ▸ dvd_zero _)⟩
  have : NoZeroDivisors r.O := ⟨fun {a b} q => or_iff_not_imp_left.2 fun n => (derivation_frame_base_change r n).left (q.trans (mul_zero a).symm)⟩
  NoZeroDivisors.to_isDomain _
theorem char_zero_of_base_field : CharZero r.O := charZero_of_inj_zero fun n q => by_contra fun n0 => by
  have := prime_quotient_substitution_relations r
  obtain ⟨k, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p e.v.hp.1.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at q
  exact ((r.matrix_bound_of_embedding_weights.1.1.pow k).mul (nat_cast_unit_of_prime_not_dvd r.matrix_bound_of_embedding_weights.1.2 e.v.hp.1 dvd_rfl c).isRegular).ne_zero q
theorem coordinate_pow_mem_of_homogeneous_system (y : r.O) : ∃ j s, (p : r.O) ∣ r.τ.1 ^ j * y - r.ι s := by
  obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField e.W)) (r.ρ y)
  exact ⟨j, (r.res.2.2.2 _).1 ⟨f, q.symm.trans (by
    rw [map_mul, map_pow, r.res.2.2.1, ← HahnSeries.ofPowerSeries_X, mul_comm]; rfl)⟩⟩
theorem exists_nsmul_mem_lattice_span {s z} (h : r.ι s = p * z) : ∃ s', z = r.ι s' := by
  obtain ⟨s', rfl⟩ := r.matrix_bound_of_embedding_weights.2.2.2 s ⟨z, h⟩
  exact ⟨s', (r.matrix_bound_of_embedding_weights.1.1.left (by simpa only [map_mul, map_natCast] using h)).symm⟩
theorem bounded_doubled_coordinates {v : BasePointFreeForms 1 e.W} (h : IsUnit v) (m : y ∈ r.A d) : ∃ w : (r.A d)ˣ, w.1.1 = r.ι v + eva_110 r d * y :=
  (is_unit_of_adic_congruence (isa_101 r d) (x := ⟨_, add_mem (generator_mem_piece r d v) (mul_mem (eval_det_mul_det_mem r d) m)⟩) (h.map (r.ι.codRestrict _ (generator_mem_piece r d)))
    ⟨⟨y, m⟩, Subtype.ext (add_sub_cancel_left _ _)⟩).imp fun _ => congrArg Subtype.val
theorem exists_uniformizer_pow_mul_unit_1 (wt : automorphic_norm_condition_1) (m : y ∈ r.A d) (h : ¬ (p : r.O) ∣ y) : ∃ i, ∃ w : (r.A (d + i))ˣ, y = r.τ.1 ^ i * w.1.1 := by
  obtain ⟨s, z, a, rfl⟩ := differential_elimination_bound r m
  obtain ⟨i, v, s', u, rfl⟩ := exists_monomial_mod_prime (mem_weight_of_fixed_of_mem_weight wt) (s := s) fun q => h (dvd_add (by simpa only [map_natCast] using map_dvd r.ι q)
    ((Dvd.intro _ rfl : (p : r.O) ∣ eva_110 r d).mul_right z))
  obtain ⟨w, q⟩ := bounded_doubled_coordinates r u (add_mem (mul_mem (tau_pow_mem r (d + i) d) (generator_mem_piece r _ s')) (mono r le_self_add a))
  refine ⟨i, w, ?_⟩
  rw [q, map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.exists_uniform_valuation_bound_of_is_algebraic.2.2, ← up r d, ← eval_det_shift_mul_pow r d i]
  ring
def exists_equivariant_coordinate_algebra (B : ℕ → Subring r.O) (m : Monotone B) (t : ∀ d, r.A d ≤ B d) : Subring r.O where
  carrier := {y | ∃ d j, r.τ.1 ^ j * y ∈ B d}
  mul_mem' := fun ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem (m le_self_add a) (m le_add_self b)⟩
  one_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun {x y} ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [show r.τ.1 ^ (j + j') * (x + y) = r.τ.1 ^ j' * (r.τ.1 ^ j * x) + r.τ.1 ^ j * (r.τ.1 ^ j' * y) by ring]
    exact add_mem (mul_mem (t _ (tau_pow_mem r _ _)) (m le_self_add a)) (mul_mem (t _ (tau_pow_mem r _ _)) (m le_add_self b))⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨d, j, a⟩ => ⟨d, j, by rw [mul_neg]; exact neg_mem a⟩
def weighted_polynomial_submodule_of_lattice_pairs : Subring r.O := exists_equivariant_coordinate_algebra r r.A (mono r) fun _ => le_rfl
theorem weighted_submodule_cancel_prime_pow (a : ℕ) (h : (p : r.O) ^ a * y ∈ weighted_polynomial_submodule_of_lattice_pairs r) : y ∈ weighted_polynomial_submodule_of_lattice_pairs r := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨d, j, h⟩ := h
    obtain ⟨s, z, m, q⟩ := differential_elimination_bound r h
    obtain ⟨s', t⟩ := exists_nsmul_mem_lattice_span r (s := s) (z := r.τ.1 ^ j * (p ^ a * y) - r.τ⁻¹.1 ^ d * z) (by
      linear_combination (norm := (rw [eva_110]; ring1)) -q)
    refine ih ⟨d, d + j, ?_⟩
    rw [pow_add, mul_assoc, sub_eq_iff_eq_add.1 t, mul_add, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact add_mem (mul_mem (tau_pow_mem r d d) (generator_mem_piece r d _)) m
theorem exists_left_inverse_in_weighted_submodule (wt : automorphic_norm_condition_1) (m : y ∈ weighted_polynomial_submodule_of_lattice_pairs r) (h : IsUnit y) : ∃ w ∈ weighted_polynomial_submodule_of_lattice_pairs r, w * y = 1 := by
  obtain ⟨d, j, m⟩ := m
  obtain ⟨i, w, q⟩ := exists_uniformizer_pow_mul_unit_1 r wt m (exists_fixed_tripotent_of_idempotent r ((r.τ.isUnit.pow j).mul h))
  obtain ⟨z, t⟩ := h.exists_left_inv
  have : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  exact ⟨z, ⟨d + i, i, (show r.τ.1 ^ i * z = r.τ.1 ^ j * w⁻¹.1.1 by
    linear_combination -(z * w⁻¹.1.1) * q + r.τ.1 ^ j * w⁻¹.1.1 * t - r.τ.1 ^ i * z * this) ▸ mul_mem (tau_pow_mem r _ j) w⁻¹.1.2⟩, t⟩
theorem exists_linear_map_of_period_uniformization (k : ℕ) (y : r.O) : ∃ y₀ ∈ weighted_polynomial_submodule_of_lattice_pairs r, ∃ w, y = y₀ + p ^ k * w := by
  induction k with
  | zero => exact ⟨0, zero_mem _, y, by simp⟩
  | succ k ih =>
    obtain ⟨y₀, m, w, rfl⟩ := ih
    obtain ⟨j, s, z, q⟩ := coordinate_pow_mem_of_homogeneous_system r w
    refine ⟨y₀ + p ^ k * (w - eva_110 r j * z), add_mem m (mul_mem (pow_mem (natCast_mem _ p) k) ⟨0, j, ?_⟩), r.τ⁻¹.1 ^ j * z, by
      rw [eva_110]; ring⟩
    exact (show r.τ.1 ^ j * (w - eva_110 r j * z) = r.ι s by linear_combination q - z * up r j) ▸ generator_mem_piece r 0 s
theorem coeff_single_one_mul_2 {α β : r.O} (a : α ∈ weighted_polynomial_submodule_of_lattice_pairs r) (b : β ∈ weighted_polynomial_submodule_of_lattice_pairs r ⊔ Subring.closure {y}) (q : y = α + p * β) : y ∈ weighted_polynomial_submodule_of_lattice_pairs r := by
  obtain ⟨d₀, j, a⟩ := a
  let B : ℕ → Subring r.O := fun d => r.A d ⊔ Subring.closure {r.τ.1 ^ j * y}
  have mul_pair_indexed_matrix_apply : Monotone B := fun _ _ l => sup_le_sup_right (mono r l) _
  have integral_mem_local_ring : ∀ d, r.A d ≤ B d := fun _ => le_sup_left
  have shifted_entries_eq_blocks : ∀ d, r.τ.1 ^ j * y ∈ B d := fun _ => le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
  obtain ⟨d₁, J, b⟩ := (sup_le (c := exists_equivariant_coordinate_algebra r B mul_pair_indexed_matrix_apply integral_mem_local_ring) (fun _ ⟨d, i, h⟩ => ⟨d, i, integral_mem_local_ring d h⟩)
    (Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, j, shifted_entries_eq_blocks 0⟩))) b
  generalize hd : d₀ + d₁ + J = d
  let Z : Subring r.O := {
    carrier := {x | ∃ a ∈ r.A d, ∃ z ∈ B d, x = a + eva_110 r d * z}
    mul_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, mul_mem m m', _, add_mem (add_mem (mul_mem (integral_mem_local_ring d m) n') (mul_mem n (integral_mem_local_ring d m')))
        (mul_mem (integral_mem_local_ring d (eval_det_mul_det_mem r d)) (mul_mem n n')), by ring⟩
    one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, add_mem m m', _, add_mem n n', by ring⟩
    zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    neg_mem' := by
      rintro _ ⟨a, m, z, n, rfl⟩
      exact ⟨_, neg_mem m, _, neg_mem n, by ring⟩ }
  have le : B d ≤ Z := sup_le (fun x m => ⟨x, m, 0, zero_mem _, by simp⟩) (Subring.closure_le.2 (Set.singleton_subset_iff.2
    ⟨_, mono r (by omega) a, _, mul_mem (integral_mem_local_ring d (tau_pow_mem r d (d₀ + d₁ + j))) (mul_pair_indexed_matrix_apply (by omega) b), by
      have := up r d
      rw [← hd] at this ⊢
      linear_combination r.τ.1 ^ j * q - r.τ.1 ^ j * β * this⟩))
  refine ⟨d, j, mem_of_recursive_expansion r (B d) (fun x m => ?_) (shifted_entries_eq_blocks d)⟩
  obtain ⟨a, k, z, n, rfl⟩ := le m
  obtain ⟨s, a', m', rfl⟩ := differential_elimination_bound r k
  exact ⟨s, _, add_mem (integral_mem_local_ring d m') n, by ring⟩

end finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
