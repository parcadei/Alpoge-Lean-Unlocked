module
public import P.PowDvdOfMemSupSpan_M37672

@[expose] public section

open Corollaries_1 Matrix Module Submodule
open scoped Classical

namespace PrimeValuations.H
variable {p : ℕ} [Fact p.Prime] {φ A B : residue_ring_mod_nat p}

def NormalizedWeightCoordinates (φ A : residue_ring_mod_nat p) : Prop := ∃ c : ZMod p, A * φ = c • (φ * A)

theorem exists_conjugate_companion_of_trace_zero (h2 : (2 : ZMod p) ≠ 0) (n : φ ≠ 0) (t : φ.trace = 0) :
    ∃ g : residue_ring_mod_nat p, g.det ≠ 0 ∧ φ = g * !![0, -φ.det; 1, 0] * g⁻¹ := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, φ = !![a, b; c, -a] := ⟨_, _, _, by
    rw [trace_fin_two] at t; rw [neg_eq_of_add_eq_zero_right t]; exact eta_fin_two φ⟩
  have k : ∀ s t, (!![s, a * s + b * t; t, c * s - a * t] : residue_ring_mod_nat p).det ≠ 0 → _ := fun s t h =>
    (⟨_, h, (mul_nonsing_inv_cancel_right _ _ h.isUnit).symm.trans (congrArg (· * _) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> ring))⟩ :
      ∃ g : residue_ring_mod_nat p, g.det ≠ 0 ∧ !![a, b; c, -a] = g * !![0, -(!![a, b; c, -a]).det; 1, 0] * g⁻¹)
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · exact k 1 1 (by
        subst hb hc
        have : a ≠ 0 := fun z => n (by subst z; ext i j; fin_cases i <;> fin_cases j <;> simp)
        simpa [← neg_add', ← two_mul, h2] using this)
    · exact k 0 1 (by simpa using hb)
  · exact k 1 0 (by simpa using hc)

theorem polynomial_bounds_of_independent_pair (h : ∀ s t : ZMod p, s • A + t • B = 0 → s = 0 ∧ t = 0) (d : A.det ≠ 0) : PolynomialListBounds 2 (span (ZMod p) {A, B}) :=
  ⟨by simpa using Matrix.range_cons_cons_empty A B _ ▸ finrank_span_eq_card (LinearIndependent.pair_iff.2 h),
    .inr ⟨rfl, A, subset_span (by simp), d⟩⟩

theorem exists_uniform_residue_bound {A B : residue_ring_mod_nat p} : A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  simp [← ext_iff, Fin.forall_fin_two, and_assoc]

theorem normalized_coordinates_iff_mem_span {D : ZMod p} (hD : D ≠ 0) (d : A.det ≠ 0) : NormalizedWeightCoordinates !![0, D; 1, 0] A ↔
    A ∈ span (ZMod p) {1, !![0, D; 1, 0]} ∨ A ∈ span (ZMod p) {!![1, 0; 0, -1], !![0, D; -1, 0]} := by
  simp only [mem_span_pair, NormalizedWeightCoordinates]
  refine ⟨fun ⟨c, e⟩ => ?_, ?_⟩
  · have := congrArg det e
    rw [det_smul, det_mul, det_mul, mul_comm, eq_comm, mul_eq_right₀ (by simp [hD, d]), Fintype.card_fin] at this
    simp [exists_uniform_residue_bound, mul_apply, vecMul, dotProduct] at e
    rcases sq_eq_one_iff.1 this with rfl | rfl
    · exact .inl ⟨A 0 0, A 1 0, by simp [exists_uniform_residue_bound]; grind⟩
    · exact .inr ⟨A 0 0, -A 1 0, by simp [exists_uniform_residue_bound]; grind⟩
  · rintro (⟨s, t, rfl⟩ | ⟨s, t, rfl⟩)
    · exact ⟨1, by simp [add_mul, mul_add, mul_comm]⟩
    · exact ⟨-1, by simp [exists_uniform_residue_bound, mul_comm]⟩

def residue_subspace_relation (φ : residue_ring_mod_nat p) (n : ZMod p) (W V : Finset (Sub p)) : Prop := W.card ≤ 2 ∧ V.card ≤ 577 ∧
  (∀ U ∈ W, PolynomialListBounds (if φ.det = 0 then 3 else 2) U ∧ (∀ A, A.det ≠ 0 → A ∈ U ∨ tensor_subspace_condition U A → NormalizedWeightCoordinates φ A) ∧
    (φ.det = 0 → ∀ A, tensor_subspace_condition U A → ∃ c : ZMod p, A = c • φ)) ∧ (∀ U ∈ V, PolynomialListBounds 2 U ∧ 1 ∉ U) ∧
  ∀ A, A.det ≠ 0 → NormalizedWeightCoordinates φ A → (∃ U ∈ W, A ∈ U) ∧ (A ^ 24 = n • 1 → (∀ k : ZMod p, A ≠ k • 1) → ∃ U ∈ V, A ∈ U)

theorem count_1 {F : Type} [Field F] (n : F) {α : Type} (s : Finset α) (f : α → F × F) (i : Set.InjOn f s)
    (h : ∀ a ∈ s, (f a).1 ^ 24 = n ∧ (f a).2 ^ 24 = n) : s.card ≤ 576 := by
  have c := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 24 n)
  refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 24 n).toFinset ×ˢ
    (Polynomial.nthRoots 24 n).toFinset) f (fun a ha => by simpa using h a ha) i).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul c c

theorem exists_residue_relation (h_loc_19667 : (24 : ZMod p) ≠ 0) (n : ZMod p) : ∃ W V, residue_subspace_relation !![0, 0; 1, 0] n W V := by
  let s := Finset.univ.filter fun x : ZMod p × ZMod p => x.1 ^ 24 = n ∧ x.2 ^ 24 = n ∧ x.1 ≠ x.2 ∧ x.1 * x.2 ≠ 0
  have valuation_bound_polynomial_eval : ∀ A : residue_ring_mod_nat p, tensor_subspace_condition (LinearMap.ker (entryLinearMap _ _ 0 1)) A → A = A 1 0 • !![0, 0; 1, 0] := fun A h => by
    have a := h !![1, 0; 0, 0] (by simp)
    have b := h !![0, 0; 1, 0] (by simp)
    have c := h !![0, 0; 0, 1] (by simp)
    simp [matrix_pairing_eq_1] at a b c
    simp [exists_uniform_residue_bound, a, b, c]
  have pd : ∀ A : residue_ring_mod_nat p, tensor_subspace_condition (LinearMap.ker (entryLinearMap _ _ 0 1)) A → A.det = 0 := fun A h => by
    rw [valuation_bound_polynomial_eval A h]; simp
  refine ⟨{LinearMap.ker (entryLinearMap _ _ 0 1)}, s.image fun x => span _ {!![x.1, 0; 0, x.2], !![0, 0; 1, 0]},
    by simp, Finset.card_image_le.trans ((count_1 n s id (Set.injOn_id _) (by simp +contextual [s])).trans (by simp)),
    fun U hU => Finset.mem_singleton.1 hU ▸ ⟨⟨?_, .inl ⟨by simp, pd⟩⟩, fun A d h => ?_, fun _ A h => ⟨_, valuation_bound_polynomial_eval A h⟩⟩,
    Finset.forall_mem_image.2 fun x hx => ?_, fun A d ⟨c, e⟩ => ?_⟩
  · have := LinearMap.finrank_range_add_finrank_ker (entryLinearMap (ZMod p) (ZMod p) (0 : Fin 2) (1 : Fin 2))
    rw [LinearMap.range_eq_top.2 fun a => ⟨!![0, a; 0, 0], rfl⟩, finrank_matrix] at this
    rw [if_pos (by simp)]
    exact Nat.add_left_cancel (n := 1) (by simpa using this)
  · have z : A 0 1 = 0 := h.resolve_right (mt (pd A) d)
    rw [det_fin_two, z, zero_mul, sub_zero] at d
    exact ⟨A 1 1 / A 0 0, by simp [exists_uniform_residue_bound, mul_apply, vecMul, dotProduct, z, left_ne_zero_of_mul d]⟩
  · simp [s] at hx
    exact ⟨polynomial_bounds_of_independent_pair (by simp +contextual [exists_uniform_residue_bound, hx]) (by simp [hx]), by simp [mem_span_pair, exists_uniform_residue_bound]; grind⟩
  have z : A 0 1 = 0 := by simpa [mul_apply, vecMul, dotProduct] using (exists_uniform_residue_bound.1 e).1
  refine ⟨⟨_, Finset.mem_singleton_self _, z⟩, fun q exists_bezout_on_zero_locus => ?_⟩
  rw [det_fin_two, z, zero_mul, sub_zero] at d
  have w : ∀ k : ℕ, (A ^ k) 0 1 = 0 ∧ (A ^ k) 0 0 = A 0 0 ^ k ∧ (A ^ k) 1 1 = A 1 1 ^ k ∧
      (A 0 0 = A 1 1 → (A ^ k) 1 0 * A 0 0 = k * A 1 0 * A 0 0 ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ, mul_apply, Fin.sum_univ_two, z, Nat.cast_succ]; grind
  obtain ⟨-, tez_100, twm_100, analytic_tensor_entry⟩ := w 24
  rw [q] at tez_100 twm_100 analytic_tensor_entry
  refine ⟨_, Finset.mem_image_of_mem _ (a := (A 0 0, A 1 1)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    by simpa using tez_100.symm, by simpa using twm_100.symm, fun k : A 0 0 = A 1 1 => exists_bezout_on_zero_locus (A 0 0) ?_, d⟩),
    mem_span_pair.2 ⟨1, A 1 0, by simp [exists_uniform_residue_bound, z]⟩⟩
  have : A 1 0 = 0 := by simpa [h_loc_19667, left_ne_zero_of_mul d] using analytic_tensor_entry k
  simp [exists_uniform_residue_bound, z, k, this]

theorem exists_residue_relation_for_swap_matrix (h2 : (2 : ZMod p) ≠ 0) (n : ZMod p) {D : ZMod p} (hD : D ≠ 0) : ∃ W V, residue_subspace_relation !![0, D; 1, 0] n W V := by
  let s := Finset.univ.filter fun x : ZMod p × ZMod p =>
    !![x.1, x.2 * D; x.2, x.1] ^ 24 = n • 1 ∧ x.2 ≠ 0
  have m1 : (1 : ZMod p) ≠ -1 := fun e => h2 (by linear_combination e)
  have c2 : PolynomialListBounds 2 (span (ZMod p) {!![1, 0; 0, -1], !![0, D; -1, 0]}) := polynomial_bounds_of_independent_pair (by simp +contextual [exists_uniform_residue_bound]) (by simp)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (algebraMap _ (AlgebraicClosure (ZMod p)) D)
  set f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have isolate_weight_component : ∀ r, f D = r * r → ∀ x ∈ s, (f x.1 + f x.2 * r) ^ 24 = f n := fun r hr x hx => by
    have w : ∀ k : ℕ, f ((!![x.1, x.2 * D; x.2, x.1] ^ k) 1 0) * r + f ((!![x.1, x.2 * D; x.2, x.1] ^ k) 1 1) =
        (f x.1 + f x.2 * r) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        simp [mul_apply, hr]; ring
    rw [← w, (Finset.mem_filter.1 hx).2.1]; simp
  refine ⟨{span _ {1, !![0, D; 1, 0]}, span _ {!![1, 0; 0, -1], !![0, D; -1, 0]}},
    insert (span _ {!![1, 0; 0, -1], !![0, D; -1, 0]})
      (s.image fun x => span _ {!![1, 0; 0, -1], !![x.1, x.2 * D; x.2, x.1]}), Finset.card_le_two,
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (count_1 (f n) s
      (fun x => (f x.1 + f x.2 * r, f x.1 + f x.2 * -r)) (fun x _ y _ e => ?_)
      fun x hx => ⟨isolate_weight_component r hr x hx, isolate_weight_component _ (by simpa using hr) x hx⟩))), fun U hU => ?_,
    Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨c2, by simp [mem_span_pair, exists_uniform_residue_bound]; grind⟩,
      Finset.forall_mem_image.2 fun x hx => ?_⟩, fun A d h => ⟨by simpa using (normalized_coordinates_iff_mem_span hD d).1 h, fun q exists_bezout_on_zero_locus => ?_⟩⟩
  · obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    have tendsto_inv_pow_at_top_zero : r ≠ 0 := fun z => hD (by simpa [z] using hr)
    have k : x.1 = y.1 := mul_left_cancel₀ h2 (f.injective (by simp only [map_mul, map_ofNat]; linear_combination a + b))
    exact Prod.ext k (f.injective (by simpa [k, tendsto_inv_pow_at_top_zero] using a))
  · rw [if_neg (by simpa using hD)]
    rcases Finset.mem_insert.1 hU with rfl | k
    · refine ⟨polynomial_bounds_of_independent_pair (by simp +contextual [exists_uniform_residue_bound]) (by simp), fun A d k => (normalized_coordinates_iff_mem_span hD d).2 (k.imp_right fun k => ?_),
        by simp [hD]⟩
      have a := k 1 (subset_span (by simp))
      have b := k !![0, D; 1, 0] (subset_span (by simp))
      simp [matrix_pairing_eq_1] at a b
      exact mem_span_pair.2 ⟨A 0 0, -A 1 0, by simp [exists_uniform_residue_bound]; grind⟩
    · obtain rfl := Finset.mem_singleton.1 k
      refine ⟨c2, fun A d k => (normalized_coordinates_iff_mem_span hD d).2 (k.symm.imp_left fun k => ?_), by simp [hD]⟩
      have a := k !![1, 0; 0, -1] (subset_span (by simp))
      have b := k !![0, D; -1, 0] (subset_span (by simp))
      simp [matrix_pairing_eq_1] at a b
      exact mem_span_pair.2 ⟨A 0 0, A 1 0, by simp [exists_uniform_residue_bound]; grind⟩
  · have := (Finset.mem_filter.1 hx).2.2
    exact ⟨polynomial_bounds_of_independent_pair (by simp [exists_uniform_residue_bound, this]; grind) (by simp), by simp [mem_span_pair, exists_uniform_residue_bound, this]; grind⟩
  rcases (normalized_coordinates_iff_mem_span hD d).1 h with k | k
  · obtain ⟨a, b, rfl⟩ := mem_span_pair.1 k
    have e : a • (1 : residue_ring_mod_nat p) + b • !![0, D; 1, 0] = !![a, b * D; b, a] := by simp [exists_uniform_residue_bound]
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (a := (a, b)) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, e ▸ q, fun z : b = 0 => exists_bezout_on_zero_locus a (by rw [z, zero_smul, add_zero])⟩)), e ▸ subset_span (by simp)⟩
  · exact ⟨_, Finset.mem_insert_self _ _, k⟩

theorem la (hp : 37 ≤ p) (h : φ ≠ 0) (t : φ.trace = 0) (n : ZMod p) : ∃ W V, residue_subspace_relation φ n W V := by
  have h_loc_19667 : (24 : ZMod p) ≠ 0 := fun z => absurd (Nat.le_of_dvd (by norm_num)
    ((ZMod.natCast_eq_zero_iff 24 p).1 (by exact_mod_cast z))) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := fun z => h_loc_19667 (by linear_combination 12 * z)
  obtain ⟨g, d, e⟩ := exists_conjugate_companion_of_trace_zero h2 h t
  obtain ⟨W, V, a, b, c, f, k⟩ : ∃ W V, residue_subspace_relation !![0, -φ.det; 1, 0] n W V := by
    by_cases z : -φ.det = 0
    exacts [z ▸ exists_residue_relation h_loc_19667 n, exists_residue_relation_for_swap_matrix h2 n z]
  generalize !![0, -φ.det; 1, 0] = ψ at e c k
  subst e
  obtain ⟨g, rfl⟩ := (isUnit_iff_isUnit_det g).2 d.isUnit
  rw [← coe_units_inv]
  have d' : (g⁻¹).1.det ≠ 0 := (isUnits_det_units _).ne_zero
  have on : ∀ A : residue_ring_mod_nat p, ∃ B, g.1 * B * (g⁻¹).1 = A := fun A => ⟨_, cancel_inverse_matrix_actions d d' A⟩
  have nm : ∀ A : residue_ring_mod_nat p, NormalizedWeightCoordinates (g.1 * ψ * (g⁻¹).1) (g.1 * A * (g⁻¹).1) ↔ NormalizedWeightCoordinates ψ A := fun A => exists_congr fun c => by
    simp only [mul_assoc, Units.inv_mul_cancel_left, ← mul_smul_comm c g.1, Units.mul_right_inj]
    simp only [← mul_assoc, ← smul_mul_assoc c _ (g⁻¹).1, Units.mul_left_inj]
  refine ⟨W.image (aeval_preserves_congruence g.1 (g⁻¹).1), V.image (aeval_preserves_congruence g.1 (g⁻¹).1), Finset.card_image_le.trans a,
    Finset.card_image_le.trans b, Finset.forall_mem_image.2 fun U hU => ?_, Finset.forall_mem_image.2 fun U hU =>
      ⟨polynomial_list_bounds_preserved d d' (f U hU).1, fun m => (f U hU).2 ((mem_transport_iff_symm_mem d d').1 (by rwa [mul_one, g.mul_inv]))⟩, fun A => ?_⟩
  · rw [det_units_conj]
    refine ⟨polynomial_list_bounds_preserved d d' (c U hU).1, fun A => ?_, fun z A => ?_⟩ <;> obtain ⟨A, rfl⟩ := on A
    · rw [det_units_conj, mem_transport_iff_symm_mem d d', tensor_subspace_change_basis_iff d d', nm]
      exact (c U hU).2.1 A
    · rw [tensor_subspace_change_basis_iff d d']
      exact fun m => ((c U hU).2.2 z A m).imp fun c e => by rw [e, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨A, rfl⟩ := on A
    rw [det_units_conj, nm, Units.conj_pow]
    refine fun x y => (k A x y).imp (fun ⟨U, u, v⟩ => ⟨_, Finset.mem_image_of_mem _ u, (mem_transport_iff_symm_mem d d').2 v⟩)
      fun z q exists_bezout_on_zero_locus => (z ?_ fun c e => exists_bezout_on_zero_locus c (by simp [e])).elim fun U u =>
        ⟨_, Finset.mem_image_of_mem _ u.1, (mem_transport_iff_symm_mem d d').2 u.2⟩
    rwa [Units.mul_inv_eq_iff_eq_mul, smul_one_mul, ← mul_smul_one, Units.mul_right_inj] at q

end PrimeValuations.H
