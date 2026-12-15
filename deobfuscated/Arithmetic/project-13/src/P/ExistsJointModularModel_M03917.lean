import P.DistLeOfRareResidueError_M31223
import P.ExistsJointModularModel_M21928

section

open scoped ENNReal
namespace w_arith.AllDegreesForm_1
open Ari_102 int_102

section h_arg_8380
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrix_tensor_identity_eq_tensor_identity (t : Matrix κ ι R) : matrix_tensor_identity n t = tensor_identity n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrix_tensor_identity, tensor_identity, h]
  · simp [matrix_tensor_identity, tensor_identity, h, Ne.symm h]

omit [Fintype n] in
theorem tensor_identity_eq_kronecker (t : Matrix κ ι R) :
    tensor_identity n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [tensor_identity, Matrix.kroneckerMap_apply]
  · simp [tensor_identity, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem tensor_identity_mul [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    tensor_identity n (s * t) = tensor_identity n s * tensor_identity n t := by
  rw [tensor_identity_eq_kronecker, tensor_identity_eq_kronecker, tensor_identity_eq_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem tensor_identity_one [DecidableEq ι] : tensor_identity n (1 : Matrix ι ι R) = 1 := by
  rw [tensor_identity_eq_kronecker, Matrix.one_kronecker_one]

theorem tensor_identity_mul_eq_one [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    tensor_identity n s * tensor_identity n t = 1 := by
  rw [← tensor_identity_mul, h, tensor_identity_one]
end h_arg_8380

section Flat
variable {R : Type} [CommRing R] {M : int_102 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def lift_subobject (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exists_joint_modular_model n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem flat_lift_subobject_pow (U : M.Sub Unit) : flat ((lift_subobject n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => mem_right_pullback_iff.trans <|
      (Sub.aeval_mem_submodule_pow (M := M.exists_joint_modular_model n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (mem_flat_symm_iff (B := U.pow (Unit × n))).trans Sub.aeval_mem_submodule_pow).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.aeval_mem_submodule_pow.symm

theorem flat_submodule_sum_prod_reindex (A : (M.exists_joint_modular_model n).Sub ι) (B : (M.exists_joint_modular_model n).Sub κ) :
    flat (A.sum_index_submodule B) = ((flat A).sum_index_submodule (flat B)).exi_108
        (complexity_select_option R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => mem_right_pullback_iff.trans <|
      (Sub.mem_sum_index_submodule_iff (M := M.exists_joint_modular_model n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.mem_selection_preimage_iff.trans Sub.mem_sum_index_submodule_iff)

omit [Fintype ι] in
theorem inverse_selection_mul_selection [DecidableEq ι] (e : κ ≃ ι) : complexity_select_option R e.symm * complexity_select_option R e = 1 := by
  rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]
end Flat

end w_arith.AllDegreesForm_1

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 int_102

section RationalUltrascale
variable {n : Type} [Fintype n] [Nonempty n]

theorem extended_cardinality_ne_zero : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem card_cast_ne_top : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem div_card_eq_zero_iff {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem div_card_finite_iff_finite {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, extended_cardinality_ne_zero (n := n)]

theorem card_mul_div_card (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel extended_cardinality_ne_zero card_cast_ne_top

theorem tendsto_div_card_zero_iff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [card_mul_div_card] using ENNReal.Tendsto.const_mul h
        (Or.inr (card_cast_ne_top (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (extended_cardinality_ne_zero (n := n)))
end RationalUltrascale

section CompleteStrictRank
variable (N : CompleteStrictRank.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def subspace_distance {ι : Type} [Fintype ι] (A B : (N.toint_102.exists_joint_modular_model n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem subspace_distance_axioms : SubobjectDistanceAxioms (N.toint_102.exists_joint_modular_model n) (subspace_distance N n) where
  ree_100 h := by rw [subspace_distance, N.ree_100 (flat.monotone h), ENNReal.zero_div]
  rel_inf_right A B := by rw [subspace_distance, subspace_distance, OrderIso.map_inf, N.rel_inf_right]
  rel_add h h' := by
    rw [subspace_distance, subspace_distance, subspace_distance, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [subspace_distance, subspace_distance, OrderIso.map_sup, derivation_compatibility_of_basis, flat_map_tensor_identity, N.rel_map]

def CompleteStrictRank.exists_joint_modular_model : CompleteStrictRank.{0} ℤ where
  toRelativeSubmoduleMeasure := RelativeSubmoduleMeasure.reindex_bounded_family (N.toint_102.exists_joint_modular_model n) (subspace_distance N n) (subspace_distance_axioms N n)
  strict h := flat.le_iff_le.1 (N.strict (div_card_eq_zero_iff.1 h))
  complete :=
    { up := fun A mono fin => by
        have arithmetic_matrix_domain_of_action : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (div_card_finite_iff_finite (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) arithmetic_matrix_domain_of_action
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card_zero_iff.2 hB
      down := fun A anti fin => by
        have arithmetic_matrix_domain_of_action : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (div_card_finite_iff_finite (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) arithmetic_matrix_domain_of_action
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card_zero_iff.2 hB }

end CompleteStrictRank

section Equiv
variable (N : CommensurableSublatticeFamily.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem CommensurableSublatticeFamily.mem_complexity_select (e : κ ≃ ι) {X : N.toint_102.Sub κ} (hX : X ∈ N.L κ) :
    X.exi_108 (complexity_select_option ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (inverse_selection_mul_selection e)).2 X hX

theorem CommensurableSublatticeFamily.shift_commutes_with_matrix_preimage (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, CommensurableSublatticeFamily.mem_complexity_select N e X.2⟩).1 =
        (N.shift s κ X).1.exi_108 (complexity_select_option ℤ e) := by
  classical
  exact (N.rectangular_matrix_relation s _ _ (inverse_selection_mul_selection e) X).2

theorem CommensurableSublatticeFamily.shift_congr (s : ℝ) {X Y : N.toint_102.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section CommensurableSublatticeFamily
variable (N : CommensurableSublatticeFamily.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def coordinate_sublattice (ι : Type) [Fintype ι] : Sublattice ((N.toint_102.exists_joint_modular_model n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem mem_coordinate_sublattice_iff_2 {ι : Type} [Fintype ι] {A : (N.toint_102.exists_joint_modular_model n).Sub ι} :
    A ∈ coordinate_sublattice N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def cos_100 (ι : Type) [Fintype ι] : coordinate_sublattice N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def scale_order_iso (s : ℝ) (ι : Type) [Fintype ι] : coordinate_sublattice N n ι ≃o coordinate_sublattice N n ι :=
  (cos_100 N n ι).trans ((N.shift s (ι × n)).trans (cos_100 N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem flat_shift (s : ℝ) {ι : Type} [Fintype ι] (A : coordinate_sublattice N n ι) :
    flat (scale_order_iso N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem scale_order_iso_eq_shift (s : ℝ) {ι : Type} [Fintype ι] (A : coordinate_sublattice N n ι) :
    cos_100 N n ι (scale_order_iso N n s ι A) = N.shift s (ι × n) (cos_100 N n ι A) :=
  (cos_100 N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_lift_pow (ι : Type) [Fintype ι] : flat ((lift_subobject n N.o).pow ι) = N.o.pow (ι × n) :=
  flat_lift_subobject_pow N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem lifted_power_mem_coordinate_sublattice (ι : Type) [Fintype ι] : (lift_subobject n N.o).pow ι ∈ coordinate_sublattice N n ι := by
  rw [mem_coordinate_sublattice_iff_2, flat_lift_pow]
  exact N.mem_valuation_subring_of_is_integral_2 _

omit [DecidableEq n] in
theorem distance_to_base_finite (A : (N.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ coordinate_sublattice N n ι) :
    subspace_distance N.toCompleteStrictRank n A ((lift_subobject n N.o).pow ι) ≠ ∞ ∧
        subspace_distance N.toCompleteStrictRank n ((lift_subobject n N.o).pow ι) A ≠ ∞ := by
  rw [subspace_distance, subspace_distance, flat_lift_pow, div_card_finite_iff_finite, div_card_finite_iff_finite]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_preimage_mem_coordinate_sublattice (t : Matrix κ ι ℤ) (A : (N.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ coordinate_sublattice N n ι)
    (B : (N.toint_102.exists_joint_modular_model n).Sub κ) (hB : B ∈ coordinate_sublattice N n κ) : A ⊓ B.exi_108 t ∈ coordinate_sublattice N n ι := by
  rw [mem_coordinate_sublattice_iff_2, OrderIso.map_inf, flat_map_tensor_identity]
  exact N.inf_matrix_preimage _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem map_sup_mem_coordinate_sublattice (t : Matrix κ ι ℤ) (A : (N.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ coordinate_sublattice N n ι)
    (B : (N.toint_102.exists_joint_modular_model n).Sub κ) (hB : B ∈ coordinate_sublattice N n κ) : A.map t ⊔ B ∈ coordinate_sublattice N n κ := by
  rw [mem_coordinate_sublattice_iff_2, OrderIso.map_sup, derivation_compatibility_of_basis]
  exact N.map_sup_mem _ _ hA _ hB

omit [Nonempty n] in
theorem matrix_map_preserves_coordinate_sublattice [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ coordinate_sublattice N n ι, A.map t ∈ coordinate_sublattice N n κ) ∧ ∀ A ∈ coordinate_sublattice N n ι,
        A.exi_108 s ∈ coordinate_sublattice N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [mem_coordinate_sublattice_iff_2, derivation_compatibility_of_basis]
    exact (N.map_mem' _ _ (tensor_identity_mul_eq_one h)).1 _ hA
  · rw [mem_coordinate_sublattice_iff_2, flat_map_tensor_identity]
    exact (N.map_mem' _ _ (tensor_identity_mul_eq_one h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sum_index_mem_coordinate_sublattice (A : (N.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ coordinate_sublattice N n ι)
    (B : (N.toint_102.exists_joint_modular_model n).Sub κ)
    (hB : B ∈ coordinate_sublattice N n κ) : A.sum_index_submodule B ∈ coordinate_sublattice N n (ι ⊕ κ) := by
  rw [mem_coordinate_sublattice_iff_2, flat_submodule_sum_prod_reindex]
  exact CommensurableSublatticeFamily.mem_complexity_select N _ (N.sum_index_mem _ hA _ hB)

omit [DecidableEq n] in
theorem mem_of_distance_tendsto_zero (A : ℕ → (N.toint_102.exists_joint_modular_model n).Sub ι) (B : (N.toint_102.exists_joint_modular_model n).Sub ι)
    (hA : ∀ k, A k ∈ coordinate_sublattice N n ι)
    (hB : Tendsto (fun k => subspace_distance N.toCompleteStrictRank n (A k) B + subspace_distance N.toCompleteStrictRank n B (A k)) atTop (𝓝 0)) :
    B ∈ coordinate_sublattice N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendsto_div_card_zero_iff (n := n)).1 ?_)
  simpa only [subspace_distance, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem scale_order_iso_add (s t : ℝ) (ι : Type) [Fintype ι] (A : coordinate_sublattice N n ι) :
    scale_order_iso N n (s + t) ι A = scale_order_iso N n s ι (scale_order_iso N n t ι A) :=
  (cos_100 N n ι).injective <| by rw [scale_order_iso_eq_shift, scale_order_iso_eq_shift, scale_order_iso_eq_shift,
                                    N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem subspace_distance_scale (s : ℝ) (ι : Type) [Fintype ι] (A B : coordinate_sublattice N n ι) :
    subspace_distance N.toCompleteStrictRank n (scale_order_iso N n s ι A).1 (scale_order_iso N n s ι B).1 =
        subspace_distance N.toCompleteStrictRank n A.1 B.1 := by
  rw [subspace_distance, subspace_distance, flat_shift, flat_shift, N.rel_shift_shift]

omit [DecidableEq n] in
theorem scaled_base_distance (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (lift_subobject n N.o).pow ι ≤ (scale_order_iso N n s ι ⟨_, lifted_power_mem_coordinate_sublattice N n ι⟩).1 ∧
      subspace_distance N.toCompleteStrictRank n (scale_order_iso N n s ι ⟨_, lifted_power_mem_coordinate_sublattice N n ι⟩).1 ((lift_subobject n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((lift_subobject n N.o).pow ι), lifted_power_mem_coordinate_sublattice N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.mem_valuation_subring_of_is_integral_2 (ι × n)⟩).1 :=
          CommensurableSublatticeFamily.shift_congr N s (flat_lift_pow ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flat_shift, e, flat_lift_pow]
    exact (N.shift_bounds s (ι × n) hs).1
  · rw [subspace_distance, flat_shift, e, flat_lift_pow, (N.shift_bounds s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right extended_cardinality_ne_zero card_cast_ne_top]

omit [DecidableEq n] [Nonempty n] in
theorem scale_map_sup (s : ℝ) (t : Matrix κ ι ℤ) (A : coordinate_sublattice N n ι) (B : coordinate_sublattice N n κ) :
    (scale_order_iso N n s κ ⟨_, map_sup_mem_coordinate_sublattice N n t A.1 A.2 B.1 B.2⟩).1 =
      (scale_order_iso N n s ι A).1.map t ⊔ (scale_order_iso N n s κ B).1 := flat.injective <| by
  rw [flat_shift]
  refine (CommensurableSublatticeFamily.shift_congr N s (by rw [OrderIso.map_sup, derivation_compatibility_of_basis]) _
    (N.map_sup_mem (tensor_identity n t) _ A.2 _ B.2)).trans
    ((N.shift_map s (tensor_identity n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, derivation_compatibility_of_basis, flat_shift, flat_shift]

omit [DecidableEq n] [Nonempty n] in
theorem scale_inf_preimage (s : ℝ) (t : Matrix κ ι ℤ) (A : coordinate_sublattice N n ι) (B : coordinate_sublattice N n κ) :
    (scale_order_iso N n s ι ⟨_, inf_preimage_mem_coordinate_sublattice N n t A.1 A.2 B.1 B.2⟩).1 =
      (scale_order_iso N n s ι A).1 ⊓ (scale_order_iso N n s κ B).1.exi_108 t := flat.injective <| by
  rw [flat_shift]
  refine (CommensurableSublatticeFamily.shift_congr N s (by rw [OrderIso.map_inf, flat_map_tensor_identity]) _
    (N.inf_matrix_preimage (tensor_identity n t) _ A.2 _ B.2)).trans
    ((N.matrix_family_compatibility s (tensor_identity n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat_map_tensor_identity, flat_shift, flat_shift]

omit [Nonempty n] in
theorem scale_map_and_preimage (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : coordinate_sublattice N n ι) :
    (scale_order_iso N n r κ ⟨_, (matrix_map_preserves_coordinate_sublattice N n t s h).1 A.1 A.2⟩).1 =
        (scale_order_iso N n r ι A).1.map t ∧
      (scale_order_iso N n r κ ⟨_, (matrix_map_preserves_coordinate_sublattice N n t s h).2 A.1 A.2⟩).1 =
          (scale_order_iso N n r ι A).1.exi_108 s := by
  have h' := tensor_identity_mul_eq_one (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flat_shift]
    refine (CommensurableSublatticeFamily.shift_congr N r (derivation_compatibility_of_basis t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.rectangular_matrix_relation r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [derivation_compatibility_of_basis, flat_shift]
  · rw [flat_shift]
    refine (CommensurableSublatticeFamily.shift_congr N r (flat_map_tensor_identity s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.rectangular_matrix_relation r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat_map_tensor_identity, flat_shift]

omit [DecidableEq n] [Nonempty n] in
theorem scale_sum_submodule (r : ℝ) (A : coordinate_sublattice N n ι) (B : coordinate_sublattice N n κ) :
    (scale_order_iso N n r (ι ⊕ κ) ⟨_, sum_index_mem_coordinate_sublattice N n A.1 A.2 B.1 B.2⟩).1 =
      (scale_order_iso N n r ι A).1.sum_index_submodule (scale_order_iso N n r κ B).1 := flat.injective <| by
  rw [flat_shift]
  refine (CommensurableSublatticeFamily.shift_congr N r (flat_submodule_sum_prod_reindex A.1 B.1) _
    (CommensurableSublatticeFamily.mem_complexity_select N _ (N.sum_index_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((CommensurableSublatticeFamily.shift_commutes_with_matrix_preimage N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.sum_index_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.scalar_family_compatibility r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flat_submodule_sum_prod_reindex, flat_shift, flat_shift]

def CommensurableSublatticeFamily.exists_joint_modular_model : CommensurableSublatticeFamily.{0} ℤ where
  toCompleteStrictRank := CompleteStrictRank.exists_joint_modular_model N.toCompleteStrictRank n
  o := lift_subobject n N.o
  L := coordinate_sublattice N n
  mem_valuation_subring_of_is_integral_2 := lifted_power_mem_coordinate_sublattice N n
  fin := distance_to_base_finite N n
  inf_matrix_preimage := inf_preimage_mem_coordinate_sublattice N n
  map_sup_mem := map_sup_mem_coordinate_sublattice N n
  map_mem' := matrix_map_preserves_coordinate_sublattice N n
  sum_index_mem := sum_index_mem_coordinate_sublattice N n
  closed := mem_of_distance_tendsto_zero N n
  shift := scale_order_iso N n
  shift_add := scale_order_iso_add N n
  rel_shift_shift := subspace_distance_scale N n
  shift_bounds := scaled_base_distance N n
  shift_map := fun s {_ _} [_] [_] t A B => scale_map_sup N n s t A B
  matrix_family_compatibility := fun s {_ _} [_] [_] t A B => scale_inf_preimage N n s t A B
  rectangular_matrix_relation := fun r {_ _} [_] [_] [_] t s h A => scale_map_and_preimage N n r t s h A
  scalar_family_compatibility := fun r {_ _} [_] [_] A B => scale_sum_submodule N n r A B

end CommensurableSublatticeFamily

end w_arith.AllDegreesForm_1

end

end
