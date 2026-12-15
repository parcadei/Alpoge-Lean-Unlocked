import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialMethods.N

def valuation_le_aeval_pow (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem exi_138 (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem con_101 (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class DominatesAckermann (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem iterate_bound_succ_1 (k R : ℕ) : valuation_le_aeval_pow F (k + 1) R = F (valuation_le_aeval_pow F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem iterate_add_2 (j i R : ℕ) : valuation_le_aeval_pow F (i + j) R = valuation_le_aeval_pow F j (valuation_le_aeval_pow F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem valuation_bound_mono_3 (k : ℕ) (h : R ≤ R') : valuation_le_aeval_pow F k R ≤ valuation_le_aeval_pow F k R' := γ.mono.iterate k h
theorem le_expanded_bound_of_level_le (k R : ℕ) : R ≤ valuation_le_aeval_pow F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class preserves_invariant_tensors (α : Type) where scaled_observable_preserves_invariant_tensors : α → ℝ
instance : preserves_invariant_tensors ℕ := ⟨(↑)⟩
instance : preserves_invariant_tensors ℝ := ⟨abs⟩
instance : preserves_invariant_tensors ℤ := ⟨fun z => z.natAbs⟩
instance : preserves_invariant_tensors ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [preserves_invariant_tensors α] {c : α} {P Q : α → Prop}
class NormalizedWeightCoordinates (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : preserves_invariant_tensors.scaled_observable_preserves_invariant_tensors c ≤ G R
class HasComplexityBound (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : preserves_invariant_tensors.scaled_observable_preserves_invariant_tensors c ≤ valuation_le_aeval_pow F k R
class RootCorootAxioms (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class PairedRepresentationBounds (b : Bool) : Prop where eq : b = true
instance : PairedRepresentationBounds (no_index true) := ⟨rfl⟩
class GeneratedFunctionAlgebra (R c : ℕ) : Prop where le : c ≤ R
inductive ExistsNormalizedWitness (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : NormalizedWeightCoordinates G R c] (h : P c) : ExistsNormalizedWitness G R P
instance : RootCorootAxioms j (no_index (i + j)) i := ⟨rfl⟩
instance [h : GeneratedFunctionAlgebra b a] : GeneratedFunctionAlgebra (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : GeneratedFunctionAlgebra b a] : GeneratedFunctionAlgebra (b + R) a := ⟨h.le.trans le_self_add⟩
instance : GeneratedFunctionAlgebra a a := ⟨le_rfl⟩
theorem HasComplexityBound.linear_differential_operator_identity (h : HasComplexityBound F k R a) : a ≤ valuation_le_aeval_pow F k R := Nat.cast_le.1 h.le
theorem HasComplexityBound.reindex_bounded_family (h : a ≤ valuation_le_aeval_pow F k R) : HasComplexityBound F k R a := ⟨Nat.cast_le.2 h⟩
theorem HasComplexityBound.up (h : preserves_invariant_tensors.scaled_observable_preserves_invariant_tensors c ≤ ((valuation_le_aeval_pow F k R : ℝ) + 3) ^ (valuation_le_aeval_pow F k R + 3)) : HasComplexityBound F (k + 1) R c := ⟨h.trans (by
  rw [iterate_bound_succ_1]; exact_mod_cast (con_101 _).trans (γ.le _))⟩
theorem HasComplexityBound.valuation_sum_mul_le_1 (h : preserves_invariant_tensors.scaled_observable_preserves_invariant_tensors c ≤ ((valuation_le_aeval_pow F k R : ℝ) + 3) ^ 2) : HasComplexityBound F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(valuation_le_aeval_pow F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [PairedRepresentationBounds (Nat.ble k k)] [h : HasComplexityBound F k R c] : NormalizedWeightCoordinates (valuation_le_aeval_pow F k) R c := ⟨h.le⟩
instance (priority := 9) HasComplexityBound.signed_prime_index [h : NormalizedWeightCoordinates id R' c] [h' : HasComplexityBound F k R R'] : HasComplexityBound F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) HasComplexityBound.measure_singleton_eq_zero [h : NormalizedWeightCoordinates (valuation_le_aeval_pow F j) R' c] [e : RootCorootAxioms j k i] [h' : HasComplexityBound F i R R'] : HasComplexityBound F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, iterate_add_2]; exact valuation_bound_mono_3 j h'.linear_differential_operator_identity))⟩
instance (priority := 11) HasComplexityBound.aeval_rational_section [h : NormalizedWeightCoordinates F R' c] [h' : HasComplexityBound F k R R'] : HasComplexityBound F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [iterate_bound_succ_1]; exact γ.mono h'.linear_differential_operator_identity))⟩
instance (priority := 20) [h : GeneratedFunctionAlgebra R a] : HasComplexityBound F k R a := .reindex_bounded_family (h.le.trans (le_expanded_bound_of_level_le k R))
instance (priority := high) [e : PairedRepresentationBounds (Nat.ble a 4000000000)] : HasComplexityBound F (k + 1) R a := .reindex_bounded_family (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (valuation_le_aeval_pow F k R + 5) := by gcongr; omega
  rw [iterate_bound_succ_1]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : HasComplexityBound F k R x] [h' : HasComplexityBound F k R y] [u : HasComplexityBound F k R a] [v : HasComplexityBound F k R b]
instance HasComplexityBound.add : HasComplexityBound F (k + 1) R (x + y) := .valuation_sum_mul_le_1 ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(valuation_le_aeval_pow F k R).cast_nonneg (α := ℝ)]))
instance HasComplexityBound.mul : HasComplexityBound F (k + 1) R (x * y) := .valuation_sum_mul_le_1 ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance HasComplexityBound.pow : HasComplexityBound F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(valuation_le_aeval_pow F k R).cast_nonneg (α := ℝ)]) (u.linear_differential_operator_identity.trans le_self_add))))
instance HasComplexityBound.derivation_valuation_bound_mono : HasComplexityBound F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem HasComplexityBound.tensor_coordinate_equiv (u : HasComplexityBound F k R (a : ℝ)) : HasComplexityBound F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : HasComplexityBound F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : HasComplexityBound F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : HasComplexityBound F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : HasComplexityBound F k R (max x y) := max_rec' (HasComplexityBound F k R) h h'
instance : HasComplexityBound F k R ⌈x⌉₊ := .reindex_bounded_family (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : HasComplexityBound F k R ⌊x⌋₊ := .reindex_bounded_family ((Nat.floor_le_ceil x).trans (HasComplexityBound.linear_differential_operator_identity inferInstance))
instance : HasComplexityBound F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(valuation_le_aeval_pow F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : HasComplexityBound F (k + 1) R (a + b) := .tensor_coordinate_equiv (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : HasComplexityBound F (k + 1) R (a * b) := .tensor_coordinate_equiv (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : HasComplexityBound F (k + 1) R (a ^ b) := .tensor_coordinate_equiv (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : HasComplexityBound F (k + 1) R a.succ := .valuation_sum_mul_le_1 ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(valuation_le_aeval_pow F k R).cast_nonneg (α := ℝ)]))
instance : HasComplexityBound F (k + 1) R a.factorial := .reindex_bounded_family (a.factorial_le_pow.trans (HasComplexityBound.linear_differential_operator_identity inferInstance))
instance : HasComplexityBound F (k + 1) R (a.choose b) := .reindex_bounded_family ((Nat.choose_le_pow a b).trans (HasComplexityBound.linear_differential_operator_identity inferInstance))
instance : HasComplexityBound F k R (max a b) := max_rec' (HasComplexityBound F k R) u v
omit v
instance : HasComplexityBound F k R (a - b) := .reindex_bounded_family ((Nat.sub_le a b).trans u.linear_differential_operator_identity)
instance : HasComplexityBound F k R (a / b) := .reindex_bounded_family ((Nat.div_le_self a b).trans u.linear_differential_operator_identity)
end
instance [a.AtLeastTwo] [u : HasComplexityBound F k R (OfNat.ofNat a : ℕ)] : HasComplexityBound F k R (no_index (OfNat.ofNat a : ℝ)) := HasComplexityBound.derivation_valuation_bound_mono (u := u)
instance : HasComplexityBound F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : HasComplexityBound F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : HasComplexityBound F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : HasComplexityBound F (k + 1) R 4).linear_differential_operator_identity))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : HasComplexityBound F k R x] [HasComplexityBound F k R y⁻¹] : HasComplexityBound F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : HasComplexityBound F k R x] : HasComplexityBound F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [HasComplexityBound F k R x⁻¹] [HasComplexityBound F k R y⁻¹] : HasComplexityBound F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [HasComplexityBound F k R x⁻¹] [HasComplexityBound F k R y] : HasComplexityBound F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [HasComplexityBound F k R x⁻¹] [HasComplexityBound F k R a] : HasComplexityBound F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : HasComplexityBound F k R x⁻¹] [h' : HasComplexityBound F k R y⁻¹] : HasComplexityBound F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => HasComplexityBound F k R x⁻¹) h h'
instance [h : HasComplexityBound F k R x] [h' : HasComplexityBound F k R y] : HasComplexityBound F k R (min x y) := min_rec' (HasComplexityBound F k R) h h'
instance [HasComplexityBound F k R x] : HasComplexityBound F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem HasComplexityBound.abs_coeff_le_norm_sum [h : HasComplexityBound F k R y] (l : |x| ≤ y) : HasComplexityBound F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem HasComplexityBound.quadratic_size_le_lift [h : HasComplexityBound F k R b] (l : a ≤ b) : HasComplexityBound F k R a := .reindex_bounded_family (l.trans h.linear_differential_operator_identity)
theorem HasComplexityBound.exi_104 (l : 1 ≤ x) : HasComplexityBound F (k + 1) R x⁻¹ := .abs_coeff_le_norm_sum (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance HasComplexityBound.inst_complexity_bound_inv : HasComplexityBound F (k + 1) R (a : ℝ)⁻¹ := .abs_coeff_le_norm_sum (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : HasComplexityBound F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := HasComplexityBound.inst_complexity_bound_inv
instance : HasComplexityBound F (k + 1) R (1 : ℝ)⁻¹ := .exi_104 le_rfl
instance : HasComplexityBound F (k + 1) R Real.pi⁻¹ := .exi_104 (one_le_two.trans Real.two_le_pi)
instance [HasComplexityBound F k R x] : HasComplexityBound F (k + 1) R √x := .abs_coeff_le_norm_sum (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [HasComplexityBound F k R a] : HasComplexityBound F k R (Real.log a) := .abs_coeff_le_norm_sum (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : HasComplexityBound F k R z] : HasComplexityBound F k R z.natAbs := ⟨h.le⟩
instance [h : HasComplexityBound F k R z] : HasComplexityBound F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : HasComplexityBound F k R a] : HasComplexityBound F k R (a : ℤ) := ⟨h.le⟩
instance [h : HasComplexityBound F k R q] : HasComplexityBound F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : HasComplexityBound F k R q] : HasComplexityBound F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [HasComplexityBound F (k + 1) R q] : HasComplexityBound F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [HasComplexityBound F k R a] (t : Fin a) : HasComplexityBound F k R t.1 := .quadratic_size_le_lift t.2.le
instance [h : HasComplexityBound F k R a] : HasComplexityBound F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : DominatesAckermann F] [h : HasComplexityBound F k R a] [e : PairedRepresentationBounds (Nat.ble b 6)] : HasComplexityBound F (k + 1) R (ack b a) := .reindex_bounded_family (by
  rw [iterate_bound_succ_1]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.linear_differential_operator_identity).trans (s.le _))
instance (priority := 15) [h : HasComplexityBound F k R a] : HasComplexityBound F (k + 1) R (no_index (F a)) := .reindex_bounded_family (by rw [iterate_bound_succ_1]; exact γ.mono h.linear_differential_operator_identity)
theorem HasComplexityBound.ana_100 {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, HasComplexityBound F k R (f t)) : HasComplexityBound F k R (s.sup f) :=
  .reindex_bounded_family (Finset.sup_le fun t m => (h t m).linear_differential_operator_identity)
theorem HasComplexityBound.pol_100 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [HasComplexityBound F k R s.card] (h : ∀ t ∈ s, HasComplexityBound F k R (f t)) : HasComplexityBound F (k + 1) R (∑ t ∈ s, f t) :=
  have := HasComplexityBound.ana_100 s h; .quadratic_size_le_lift (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem HasComplexityBound.witt_filtration_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} [HasComplexityBound F k R s.card] (h : ∀ t ∈ s, HasComplexityBound F k R (f t)) : HasComplexityBound F (k + 1) R (∏ t ∈ s, f t) :=
  have := HasComplexityBound.ana_100 s h; .quadratic_size_le_lift (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem HasComplexityBound.sum_sq_norm_inner_matrix_mul_vec_eq (h : HasComplexityBound F k R c) : NormalizedWeightCoordinates (valuation_le_aeval_pow F k) R c := ⟨h.le⟩
theorem le_iterate_bounded_step (a : ℕ) [h : HasComplexityBound F k R a] : a ≤ F^[k] R := h.linear_differential_operator_identity
theorem abs_le_iterated_bound (x : ℝ) [h : HasComplexityBound F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, exi_138⟩
instance : DominatesAckermann (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (valuation_le_aeval_pow F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (le_expanded_bound_of_level_le k _)⟩
end
omit γ
theorem factorial_exp_bound_le_log_sum (h : a ≤ G R) : NormalizedWeightCoordinates G R a := ⟨Nat.cast_le.2 h⟩
theorem normalized_weight_coordinates_id (h : a ≤ R) : NormalizedWeightCoordinates id R a := factorial_exp_bound_le_log_sum h
theorem ExistsNormalizedWitness.elim {q : Prop} (h : ExistsNormalizedWitness G R P) (f : ∀ c, P c → ∀ [NormalizedWeightCoordinates G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem ExistsNormalizedWitness.iff {P : ℕ → Prop} : ExistsNormalizedWitness G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (NormalizedWeightCoordinates.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := factorial_exp_bound_le_log_sum l; ⟨c, h⟩⟩
theorem ExistsNormalizedWitness.ex (h : ExistsNormalizedWitness G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def EventuallyRingHom (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : NormalizedWeightCoordinates G R (EventuallyRingHom G R) := ⟨le_rfl⟩
theorem ExistsNormalizedWitness.projective_point_condition_mono {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [NormalizedWeightCoordinates G' R' c], Q c) (h : ExistsNormalizedWitness G' R' P) [u : NormalizedWeightCoordinates G R (EventuallyRingHom G' R')] : ExistsNormalizedWitness G R Q :=
  h.elim fun c h => have q := f c h; have : NormalizedWeightCoordinates G R c := ⟨(NormalizedWeightCoordinates.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive ExistsNormalizedWeight (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : NormalizedWeightCoordinates G R c⁻¹] (h : P c) : ExistsNormalizedWeight G R P
theorem ExistsNormalizedWitness.exi_103 {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, ExistsNormalizedWitness G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, NormalizedWeightCoordinates G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, NormalizedWeightCoordinates G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def IntegralMatrixHypotheses (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, valuation_le_aeval_pow F k R ≤ c → P c
theorem IntegralMatrixHypotheses.eve_100 {P Q : ℕ → Prop} (h : IntegralMatrixHypotheses F k R P) (h' : IntegralMatrixHypotheses F k R Q) : IntegralMatrixHypotheses F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem IntegralMatrixHypotheses.mono {P Q : ℕ → Prop} (h : IntegralMatrixHypotheses F k R P) (f : ∀ c, P c → Q c) : IntegralMatrixHypotheses F k R Q := fun c l => f c (h c l)
theorem IntegralMatrixHypotheses.exists {P : ℕ → Prop} (h : IntegralMatrixHypotheses F k R P) : ExistsNormalizedWitness (valuation_le_aeval_pow F k) R P := ExistsNormalizedWitness.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem uniform_threshold_of_eventually (a : ℕ) [u : HasComplexityBound F k R a] : IntegralMatrixHypotheses F k R (a ≤ ·) := fun _ => u.linear_differential_operator_identity.trans
theorem eventually_norm_sub_fderiv_le_second_variable {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [NormalizedWeightCoordinates id n e], IntegralMatrixHypotheses F k R (P e)) : ExistsNormalizedWitness (valuation_le_aeval_pow F k) R fun c => ∀ e ≤ n, P e c :=
  ExistsNormalizedWitness.iff.2 ⟨_, le_rfl, fun e l => have := normalized_weight_coordinates_id l; h e _ le_rfl⟩
def PadicComplexValuation (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := IntegralMatrixHypotheses F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem PadicComplexValuation.reindex_bounded_family (c : ℕ) [u : HasComplexityBound F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : PadicComplexValuation F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.linear_differential_operator_identity.trans l))
instance : HasComplexityBound F k R (valuation_le_aeval_pow F k R) := .reindex_bounded_family le_rfl
theorem PadicComplexValuation.analytic_at_matrix_of : PadicComplexValuation F (k + 1) R fun x => x := .reindex_bounded_family 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem PadicComplexValuation.const (a : ℝ) [HasComplexityBound F k R a] : PadicComplexValuation F k R fun _ => a := .reindex_bounded_family ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem PadicComplexValuation.add (hf : PadicComplexValuation F k R f) (hg : PadicComplexValuation F k R g) : PadicComplexValuation F (k + 1) R fun x => f x + g x := .reindex_bounded_family (valuation_le_aeval_pow F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem PadicComplexValuation.mul (hf : PadicComplexValuation F k R f) (hg : PadicComplexValuation F k R g) : PadicComplexValuation F (k + 1) R fun x => f x * g x := .reindex_bounded_family (valuation_le_aeval_pow F k R + valuation_le_aeval_pow F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem PadicComplexValuation.pow {n : ℕ} [HasComplexityBound F k R n] (hf : PadicComplexValuation F k R f) : PadicComplexValuation F (k + 1) R fun x => f x ^ n := .reindex_bounded_family (valuation_le_aeval_pow F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def Int_100 (t : ℕ) (f : ℕ → ℕ) : Prop := ExistsNormalizedWitness id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem Int_100.reindex_bounded_family (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : Int_100 t f := ExistsNormalizedWitness.iff.2 ⟨t, le_rfl, h⟩
theorem Int_100.le (h : Int_100 t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := ExistsNormalizedWitness.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem Int_100.const (n : ℕ) : Int_100 n fun _ => n := .reindex_bounded_family fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem Int_100.analytic_at_matrix_of : Int_100 1 fun X => X := .reindex_bounded_family fun _ _ => (pow_one _).ge
theorem Int_100.mul (h : Int_100 s f) (h' : Int_100 t g) : Int_100 (s + t) fun X => f X * g X :=
  .reindex_bounded_family fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem Int_100.add (h : Int_100 s f) (h' : Int_100 t g) : Int_100 (s + t + 1) fun X => f X + g X := .reindex_bounded_family fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem Int_100.pow (h : Int_100 s f) (n : ℕ) : Int_100 (s * n) fun X => f X ^ n := .reindex_bounded_family fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem Int_100.mono (h : Int_100 s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : Int_100 s g := .reindex_bounded_family fun X l => (u X l).trans (h.le X l)
end

end PolynomialMethods.N
