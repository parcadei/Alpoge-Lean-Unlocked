import P.SquareCornerBounds_M38277
import P.LieWordBoundOfInjectiveSumElim_M54676

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem tmul_mem_box {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem box_induction {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem box_mono_2 {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem mem_box_top (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact tmul_mem_box trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem tmul_mem_tensor_sums {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ sums_1 k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem tensor_sums_induction {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ sums_1 k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem sums_mono {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : sums_1 k A A' ≤ sums_1 k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem valuation_zero_1 (h : valued_family_condition b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem evaluation_condition_smul (h : valued_family_condition b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem valuation_basis_eq_one (h : valued_family_condition b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using evaluation_condition_smul h 1 l

theorem unit_norm_and_coeff_le (h : valued_family_condition b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem linear_independent_of_valued_family (h : valued_family_condition b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := unit_norm_and_coeff_le h a l
  rw [ha, valuation_zero_1 h] at this
  simpa using this

end Linear

theorem val_131 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  unfold eta_100
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem matrix_bounds_of_pow (x : ℝ≥0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  unfold eta_100
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem ratio_multiplier_antitone {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : eta_100 y ≤ eta_100 x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem multiplier_one : eta_100 1 = 0 := by simp [eta_100]

theorem subspace_measure_nonneg_1 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ eta_100 x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem tensor_iterate_apply (D : Derivation k F F) (i : ℕ) (u q : F) : exists_congruent_lift_of_small_coordinates D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [exists_congruent_lift_of_small_coordinates, Module.End.pow_apply]

theorem coordinate_lift_smul (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : exists_congruent_lift_of_small_coordinates D i (f • s) = f * exists_congruent_lift_of_small_coordinates D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', tensor_iterate_apply, tensor_iterate_apply, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem mem_cone_ideal_iff_1 {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ exists_computable_phase_bound D i ↔ ∀ j < i, exists_congruent_lift_of_small_coordinates D j s = 0 := by
  simp [exists_computable_phase_bound, Submodule.mem_iInf]

theorem eq_zero_of_valuation_independence (D : Derivation k F F) : exists_computable_phase_bound D 0 = ⊤ := by
  ext s
  simp [mem_cone_ideal_iff_1]

theorem filtration_inf_ker (D : Derivation k F F) (i : ℕ) : exists_computable_phase_bound D (i + 1) = exists_computable_phase_bound D i ⊓ LinearMap.ker (exists_congruent_lift_of_small_coordinates D i) := by
  ext s
  simp only [mem_cone_ideal_iff_1, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem derivation_bound_antitone (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : exists_computable_phase_bound D j ≤ exists_computable_phase_bound D i :=
  fun _ hs => mem_cone_ideal_iff_1.2 fun m hm => mem_cone_ideal_iff_1.1 hs m (hm.trans_le h)

theorem smul_mem_phase_bound {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ exists_computable_phase_bound D i) : f • s ∈ exists_computable_phase_bound D i :=
  mem_cone_ideal_iff_1.2 fun j hj => by rw [coordinate_lift_smul, mem_cone_ideal_iff_1.1 hs j hj, mul_zero]

theorem smul_eq_tmul_one_mul (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem tmul_mul_mem_box {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine box_induction (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_box (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem smul_mem_box_left {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [smul_eq_tmul_one_mul]
  exact tmul_mul_mem_box h (fun f hf => by simpa using hf) hs

theorem tmul_mul_mem_sums {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ sums_1 k A A') : u ⊗ₜ[k] u' * s ∈ sums_1 k B B' := by
  refine tensor_sums_induction (p := fun s => u ⊗ₜ[k] u' * s ∈ sums_1 k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_tensor_sums (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem support_partial_degree_add (E E' : CartierDivisor k F) : (E + E').finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels + E'.finrank_adjoin_le_card_of_galois_labels :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem weight_single_1 (P : Place_1 k F) (n : ℤ) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def divisor_degree_2 : CartierDivisor k F →+ ℤ := AddMonoidHom.mk' CartierDivisor.finrank_adjoin_le_card_of_galois_labels support_partial_degree_add

theorem adjoint_degree_zero : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (0 : CartierDivisor k F) = 0 := map_zero (divisor_degree_2 (k := k) (F := F))

theorem neg_label_value (E : CartierDivisor k F) : (-E).finrank_adjoin_le_card_of_galois_labels = -E.finrank_adjoin_le_card_of_galois_labels := map_neg divisor_degree_2 E

theorem total_degree_aeval_le_of_affine_1 (E E' : CartierDivisor k F) : (E - E').finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels - E'.finrank_adjoin_le_card_of_galois_labels := map_sub divisor_degree_2 E E'

theorem galois_rank_mul (n : ℤ) (E : CartierDivisor k F) : (n • E).finrank_adjoin_le_card_of_galois_labels = n * E.finrank_adjoin_le_card_of_galois_labels := map_zsmul divisor_degree_2 n E

theorem place_ext_of_ring_eq {P P' : Place_1 k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem restrict_scalars_lifts_zero (D : Derivation k F F) : CompatibleReductionLift (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace FrameFields
variable {X : Frame k F} (Q : FrameFields X)

theorem tensor_embedding_apply (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem section_map_smul (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [smul_eq_tmul_one_mul, map_mul, tensor_embedding_apply, map_one, mul_one, Algebra.smul_def]

end FrameFields

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
