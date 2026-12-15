import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.PolynomialDifferentiation_1
open Set

theorem coordinate_sum_filtration_of_card_le {α : Type} {OrthogonalParitySystem : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (local_congruence_of_intertwining : ∀ {b b' Y}, b ≤ b' → OrthogonalParitySystem b Y → OrthogonalParitySystem b' Y) (integral_coordinate_specialization : ∀ b Z, OrthogonalParitySystem b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, OrthogonalParitySystem (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → OrthogonalParitySystem b Y → T Y ⊆ O Y ∨ ∃ Z, OrthogonalParitySystem b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → OrthogonalParitySystem b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, OrthogonalParitySystem (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := integral_coordinate_specialization b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => local_congruence_of_intertwining k (map_ring_bifiltration_exp_mul_exp W (s m))⟩
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := integral_coordinate_specialization b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (map_ring_bifiltration_exp_mul_exp W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (SubspaceDivisorData GermExpressionBound : Set A → Prop)
def valuation_tuple_equivalent (W : Set A) : Prop := SubspaceDivisorData W ∧ W.Nonempty ∧ ∀ Y Z, SubspaceDivisorData Y → SubspaceDivisorData Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def scaled_product_le (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, valuation_tuple_equivalent SubspaceDivisorData (c i) ∧ c i ⊆ W}
def bounded_polynomial_projection (W : Set A) : ℤ := (sInf {n | ∃ S, GermExpressionBound S ∧ W ⊆ S ∧ scaled_product_le SubspaceDivisorData S = n} : ℕ) - (scaled_product_le SubspaceDivisorData W : ℤ)
def NumberFieldGenerationBounds (V W : Set A) : Prop := valuation_tuple_equivalent SubspaceDivisorData W ∧ W ⊆ V ∧ ∀ W', valuation_tuple_equivalent SubspaceDivisorData W' → W ⊂ W' → W' ⊆ V → bounded_polynomial_projection SubspaceDivisorData GermExpressionBound W < bounded_polynomial_projection SubspaceDivisorData GermExpressionBound W'
end
def exists_simple_lie_algebra_realization {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem symplectic_similitude_product_transport {A B : Type} {X : Set A} {τ : A → B} {SubspaceDivisorData GermExpressionBound : Set A → Prop} {h_arg_5772 h_arg_151 : Set B → Prop} {S : Set B}
    (exi_145 : ∀ Z, h_arg_5772 Z → SubspaceDivisorData (exists_simple_lie_algebra_realization X τ Z)) (up : ∀ Y, SubspaceDivisorData Y → ∃ Z, h_arg_5772 Z ∧ Z ⊆ S ∧ exists_simple_lie_algebra_realization X τ Z = Y)
    (h : ∀ Z Z', h_arg_5772 Z → h_arg_5772 Z' → Z ⊆ S → exists_simple_lie_algebra_realization X τ Z ⊆ exists_simple_lie_algebra_realization X τ Z' → Z ⊆ Z') (e0 : h_arg_5772 ∅) (un : ∀ Y Z, h_arg_5772 Y → h_arg_5772 Z → h_arg_5772 (Y ∪ Z))
    (sp : ∀ Y, GermExpressionBound Y ↔ ∃ T, h_arg_151 T ∧ T ⊆ S ∧ Y = exists_simple_lie_algebra_realization X τ T) (hS : h_arg_151 S) (c0 : ∀ T, h_arg_151 T → h_arg_5772 T)
    (s0 : ∀ W, valuation_tuple_equivalent h_arg_5772 W → ∃ T, IsLeast {T | h_arg_151 T ∧ W ⊆ T} T) (fou_104 : ∀ W W', W ⊆ W' → scaled_product_le h_arg_5772 W ≤ scaled_product_le h_arg_5772 W')
    {V : Set B} (v1 : h_arg_5772 V) (v2 : V ⊆ S) : {Y | NumberFieldGenerationBounds SubspaceDivisorData GermExpressionBound (exists_simple_lie_algebra_realization X τ V) Y} ⊆ exists_simple_lie_algebra_realization X τ '' {W | NumberFieldGenerationBounds h_arg_5772 h_arg_151 V W} := by
  have local_congruence_of_intertwining : ∀ {Z Z'}, Z ⊆ Z' → exists_simple_lie_algebra_realization X τ Z ⊆ exists_simple_lie_algebra_realization X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, h_arg_5772 Z → h_arg_5772 Z' → Z ⊆ S → Z' ⊆ S → (exists_simple_lie_algebra_realization X τ Z ⊂ exists_simple_lie_algebra_realization X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, local_congruence_of_intertwining⟩ (not_congr ⟨h _ _ b a d, local_congruence_of_intertwining⟩)
  have s1 : ∀ W, valuation_tuple_equivalent h_arg_5772 W → W ⊆ S → valuation_tuple_equivalent SubspaceDivisorData (exists_simple_lie_algebra_realization X τ W) := fun W w c =>
    ⟨exi_145 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, -, rfl⟩ := up Y y
      obtain ⟨Z, map_zeta_ratio_inv_action, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action (h W _ w.1 (un _ _ mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp local_congruence_of_intertwining local_congruence_of_intertwining⟩
  have s2 : ∀ Y, valuation_tuple_equivalent SubspaceDivisorData Y → ∃ W, valuation_tuple_equivalent h_arg_5772 W ∧ W ⊆ S ∧ exists_simple_lie_algebra_realization X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (exi_145 Y a) (exi_145 Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have mollify_support_and_fderiv : ∀ Z, h_arg_5772 Z → Z ⊆ S → scaled_product_le SubspaceDivisorData (exists_simple_lie_algebra_realization X τ Z) = scaled_product_le h_arg_5772 Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ => by
      choose W tez_100 twm_100 analytic_tensor_entry using fun i => s2 _ (mul_106 i).1
      exact ⟨W, fun i i' u => (lt (tez_100 i).1 (tez_100 i').1 (twm_100 i) (twm_100 i')).1 (by rw [analytic_tensor_entry, analytic_tensor_entry]; exact shifted_commutator_sandwich_eq_zero u),
        fun i => ⟨tez_100 i, h _ _ (tez_100 i).1 z (twm_100 i) (by rw [analytic_tensor_entry]; exact (mul_106 i).2)⟩⟩,
    fun ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ => ⟨fun i => exists_simple_lie_algebra_realization X τ (k i), fun i i' u => (lt (mul_106 i).1.1 (mul_106 i').1.1 ((mul_106 i).2.trans c)
      ((mul_106 i').2.trans c)).2 (shifted_commutator_sandwich_eq_zero u), fun i => ⟨s1 _ (mul_106 i).1 ((mul_106 i).2.trans c), local_congruence_of_intertwining (mul_106 i).2⟩⟩⟩)
  have transfer_definable_iff_from_distinguished_model : ∀ W, valuation_tuple_equivalent h_arg_5772 W → W ⊆ S → bounded_polynomial_projection SubspaceDivisorData GermExpressionBound (exists_simple_lie_algebra_realization X τ W) = bounded_polynomial_projection h_arg_5772 h_arg_151 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, matrix_submodule_bound_combined⟩ := s0 W w
    have residue_parameter_endomorphism : T ⊆ S := matrix_submodule_bound_combined ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, GermExpressionBound Y ∧ exists_simple_lie_algebra_realization X τ W ⊆ Y ∧ scaled_product_le SubspaceDivisorData Y = n} (scaled_product_le h_arg_5772 T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, residue_parameter_endomorphism, rfl⟩, local_congruence_of_intertwining t2, mollify_support_and_fderiv T (c0 T t1) residue_parameter_endomorphism⟩, by
        rintro _ ⟨Y, y, triple_sub_one_mul_eq_zero, rfl⟩
        obtain ⟨T', u1, mem_subfield_of_algebraic_sequence, rfl⟩ := (sp Y).1 y
        rw [mollify_support_and_fderiv T' (c0 T' u1) mem_subfield_of_algebraic_sequence]
        exact fou_104 _ _ (matrix_submodule_bound_combined ⟨u1, h _ _ w.1 (c0 T' u1) c triple_sub_one_mul_eq_zero⟩)⟩
    have b : IsLeast {n | ∃ T, h_arg_151 T ∧ W ⊆ T ∧ scaled_product_le h_arg_5772 T = n} (scaled_product_le h_arg_5772 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, mem_subfield_of_algebraic_sequence, rfl⟩; exact fou_104 _ _ (matrix_submodule_bound_combined ⟨u1, mem_subfield_of_algebraic_sequence⟩)⟩
    rw [bounded_polynomial_projection, bounded_polynomial_projection, a.csInf_eq, b.csInf_eq, mollify_support_and_fderiv W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← transfer_definable_iff_from_distinguished_model W w c, ← transfer_definable_iff_from_distinguished_model W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (local_congruence_of_intertwining u')

end PolynomialMethods.B.PolynomialDifferentiation_1
