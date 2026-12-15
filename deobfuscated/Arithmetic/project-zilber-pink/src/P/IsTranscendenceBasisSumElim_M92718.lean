import P.AdditionFormulaDerivatives_M20977

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix Polynomial Module LieAlgebra LieModule
open IsNilpotent (exp)

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
theorem is_transcendence_basis_sum_elim {S : Set (ι → k)} (h : Submodule.span k S = ⊤) : ∃ P P' : Matrix ι ι k, P * P' = 1 ∧ ∀ i, Pᵀ i ∈ S := by
  let b := Basis.ofSpan h.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun k ι))
  refine ⟨_, _, (Pi.basisFun k ι).toMatrix_mul_toMatrix_flip b', fun i => ?_⟩
  have : b' i ∈ S := Basis.ofSpan_subset h.ge ⟨_, (b.reindex_apply _ i).symm⟩
  exact this
theorem mul_eq_mul_diagonal_iff (A P : Matrix ι ι R) (d : ι → R) : A * P = P * diagonal d ↔ ∀ i, A *ᵥ Pᵀ i = d i • Pᵀ i := by
  rw [← Matrix.ext_iff, forall_comm]
  simp only [funext_iff, mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm (d _)]
  rfl
abbrev InvariantLieSubalgebra (A : Matrix ι ι k) : Prop := End.IsSemisimple (toLin' A)
theorem exists_simultaneous_diagonalization_1 [IsAlgClosed k] {κ : Type} (f : κ → Matrix ι ι k) (cm : ∀ i j, f i * f j = f j * f i) (s : ∀ i, InvariantLieSubalgebra (f i)) :
    ∃ (P P' : Matrix ι ι k) (d : κ → ι → k), P * P' = 1 ∧ ∀ j, f j * P = P * diagonal (d j) := by
  have := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute (fun i => toLin' (f i))
    (fun i j _ => (toLin'_mul _ _).symm.trans ((congrArg _ (cm i j)).trans (toLin'_mul _ _))) fun i => End.iSup_maxGenEigenspace_eq_top _
  obtain ⟨P, P', e, h⟩ := is_transcendence_basis_sum_elim (S := {v | ∃ χ : κ → k, ∀ j, f j *ᵥ v = χ j • v}) (top_unique (this.ge.trans (iSup_le fun χ v a =>
    Submodule.subset_span ⟨χ, fun j => End.mem_eigenspace_iff.1
      (((s j).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).le ((Submodule.mem_iInf _).1 a j))⟩)))
  choose χ h using h
  exact ⟨P, P', fun j i => χ i j, e, fun j => (mul_eq_mul_diagonal_iff _ _ _).2 fun i => h i j⟩
theorem aeval_matrix_map (φ : K →+* k) (A : Matrix ι ι K) (p : K[X]) : (aeval A p).map φ = aeval (A.map φ) (p.map φ) :=
  (hom_eval₂ p _ φ.mapMatrix A).trans (by
    rw [aeval_def, eval₂_map]; congr 1; ext a i j; simp [algebraMap_matrix_apply, apply_ite φ])
theorem invariant_of_separable_minpoly_map (φ : K →+* k) {A : Matrix ι ι K} (h : (minpoly K A).Separable) : InvariantLieSubalgebra (A.map φ) := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (h.map (f := φ)).squarefree ?_
  exact (aeval_algHom_apply toLinAlgEquiv' _ _).trans (by rw [← aeval_matrix_map, minpoly.aeval, Matrix.map_zero _ (map_zero φ), map_zero])
theorem lam {G κ : Type} [AddCommGroup G] [Finite κ] (a : κ → G) : ∃ f : G →+ ℚ, ∀ i, (∀ m : ℕ, 0 < m → m • a i ≠ 0) → f (a i) ≠ 0 := by
  let j := TensorProduct.mk ℤ ℚ G 1
  obtain ⟨f, h⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun i : {i // j (a i) ≠ 0} => j (a i.1)) fun i => i.2
  refine ⟨f.toAddMonoidHom.comp j.toAddMonoidHom, fun i t => h ⟨i, fun z => ?_⟩⟩
  obtain ⟨m, hm⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) j).1 z
  exact t m.1.natAbs (Int.natAbs_pos.2 (nonZeroDivisors.coe_ne_zero m)) (natAbs_nsmul_eq_zero.2 hm)
theorem matrix_intertwining_of_nontorsion (inj : ∀ x, complex_structure_intertwine_1 c k x = 0 → x = 0) {P P' g : Matrix ι ι k} (e : P * P' = 1) {G : Type} [AddCommGroup G] (d : ι → G)
    (mul_le_small_rpow : ∀ i, d i ≠ 0 → ∀ m : ℕ, 0 < m → m • d i ≠ 0)
    (transfer_invariant_valuation_predicate : ∀ i a b, (P' * complex_structure_intertwine_1 c k (Pᵀ i) * P) a b ≠ 0 → d a = d i + d b ∧ (d i = 0 → a = b)) (h : g ∈ LocalSiegelChart k c)
    (hg : ∀ a b, d a ≠ d b → (P' * g * P) a b = 0) (i : ι) (hi : d i = 0) : g *ᵥ Pᵀ i = Pᵀ i := by
  obtain ⟨f, hf⟩ := lam d
  exact grading_compatibility_of_conjugation inj e (f ∘ d) (fun j a b p => ⟨(congrArg f (transfer_invariant_valuation_predicate j a b p).1).trans (f.map_add _ _), fun z => (transfer_invariant_valuation_predicate j a b p).2
    (by_contra fun q => hf j (mul_le_small_rpow j q) z)⟩) h (fun a b p => hg a b fun q => p (congrArg f q)) i ((congrArg f hi).trans f.map_zero)
theorem exists_uniform_residue_bound {P P' A M : Matrix ι ι k} {d : ι → k} (e : P * P' = 1) (h : A * P = P * diagonal d) {u v : k}
    (r : A * M = u • (M * A) + v • M) {a b} (z : (P' * M * P) a b ≠ 0) : d a = u * d b + v := by
  have e' := mul_eq_one_comm.1 e
  have h' : P' * A = diagonal d * P' := by rw [← mul_one (P' * A), ← e, ← mul_assoc, mul_assoc P', h, ← mul_assoc, e', one_mul]
  have : diagonal d * (P' * M * P) = u • (P' * M * P * diagonal d) + v • (P' * M * P) := by
    rw [mul_assoc _ P, ← h, ← mul_assoc, ← mul_assoc, ← h', mul_assoc P' A, r]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have := congrFun (congrFun this a) b
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem bracket_eq_zero_of_fixed_by_pow {P P' A M : Matrix ι ι k} {d : ι → k} (e : P * P' = 1) (h : A * P = P * diagonal d)
    (s : ∀ i j, d i = d j → i = j ∨ d i = 0) (r : A * M = M * A) {μ : k} (z : ∀ v, A *ᵥ v = 0 → M *ᵥ v = μ • v) :
    ∃ γ, M * P = P * diagonal γ ∧ ∀ i, d i = 0 → γ i = μ := by
  classical
  refine ⟨fun i => if d i = 0 then μ else (P' * M * P) i i, (mul_eq_mul_diagonal_iff _ _ _).2 fun i => ?_, fun i a => if_pos a⟩
  split_ifs with p
  · exact z _ (by rw [(mul_eq_mul_diagonal_iff _ _ _).1 h, p, zero_smul])
  · have : M * P = P * (P' * M * P) := by simp only [← mul_assoc, e, one_mul]
    funext a
    refine (congrFun (congrFun this a) i).trans ((Finset.sum_eq_single i (fun j _ q => ?_) (by simp)).trans (mul_comm _ _))
    refine mul_eq_zero_of_right _ (by_contra fun t => ?_)
    have := exists_uniform_residue_bound e h (u := 1) (v := 0) (by simpa using r) t
    exact (s i j (by simpa using this.symm)).elim q.symm p

section
variable [Algebra K k]
theorem linear_map_comp_mul_vec (φ : k →ₗ[K] K) (M : Matrix ι ι K) (y : ι → k) : φ ∘ (M.map (algebraMap K k) *ᵥ y) = M *ᵥ (φ ∘ y) := by
  ext; simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem eq_of_rat_linear_forms {y : ι → k} (h : ∀ φ : k →ₗ[K] K, φ ∘ y = 0) : y = 0 :=
  funext fun i => (forall_dual_apply_eq_zero_iff K _).1 fun φ => congrFun (h φ) i
variable (k) in
def ex (U : Submodule K (ι → K)) : Submodule k (ι → k) := .span k ((fun x => algebraMap K k ∘ x) '' U)
variable {U : Submodule K (ι → K)}
theorem mem_ex_of_exp_bound {x} (h : x ∈ U) : algebraMap K k ∘ x ∈ ex k U := Submodule.subset_span ⟨x, h, rfl⟩
theorem ex_le_exp_mul {W : Submodule k (ι → k)} (h : ∀ x ∈ U, algebraMap K k ∘ x ∈ W) : ex k U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem mul_vec_zero_on_extension {N : Matrix ι ι k} (h : ∀ x ∈ U, N *ᵥ (algebraMap K k ∘ x) = 0) {y} (m : y ∈ ex k U) : N *ᵥ y = 0 :=
  ex_le_exp_mul (W := LinearMap.ker N.mulVecLin) h m
theorem mem_extension_iff_linear_tests {y} : y ∈ ex k U ↔ ∀ φ : k →ₗ[K] K, φ ∘ y ∈ U := by
  obtain ⟨f, hf⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let π := LinearMap.toMatrix' (U.subtype ∘ₗ f)
  have p1 : ∀ x, π *ᵥ x = (f x).1 := fun x => by simp [π]
  have p2 : ∀ x ∈ U, (π - 1) *ᵥ x = 0 := fun x a => by
    rw [sub_mulVec, p1, one_mulVec, sub_eq_zero]; exact congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, a⟩)
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · have := linear_map_comp_mul_vec φ (π - 1) y
    rw [mul_vec_zero_on_extension (fun x a => by rw [← map_mul_vec, p2 x a]; ext; simp) h, sub_mulVec, p1, one_mulVec,
      show φ ∘ (0 : ι → k) = 0 from funext fun _ => φ.map_zero, eq_comm, sub_eq_zero] at this
    exact this ▸ (f _).2
  · have : (π - 1).map (algebraMap K k) *ᵥ y = 0 := eq_of_rat_linear_forms fun φ => by rw [linear_map_comp_mul_vec, p2 _ (h φ)]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mulVec, one_mulVec, sub_eq_zero] at this
    rw [← this, show π.map (algebraMap K k) *ᵥ y = ∑ j, y j • algebraMap K k ∘ (π *ᵥ Pi.single j 1) by
      ext; simp [mulVec, dotProduct, mul_comm, Pi.single_apply]]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (mem_ex_of_exp_bound (p1 _ ▸ (f _).2))
theorem kernel_mem_scalar_extension {M : Matrix ι ι K} (h : ∀ x, M *ᵥ x = 0 → x ∈ U) {y : ι → k} (e : M.map (algebraMap K k) *ᵥ y = 0) : y ∈ ex k U :=
  mem_extension_iff_linear_tests.2 fun φ => h _ (by rw [← linear_map_comp_mul_vec, e]; exact funext fun _ => φ.map_zero)
theorem exists_representatives_preserving_relations : ∃ φ : k →ₗ[K] K, ∀ a, φ (algebraMap K k a) = a :=
  ((Algebra.linearMap K k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K k).injective)).imp
    fun _ h => LinearMap.congr_fun h
theorem mem_of_scalar_extension_mem {x} (h : algebraMap K k ∘ x ∈ ex k U) : x ∈ U :=
  let ⟨φ, a⟩ := exists_representatives_preserving_relations (K := K) (k := k); (funext fun i => a (x i) : φ ∘ algebraMap K k ∘ x = x) ▸ mem_extension_iff_linear_tests.1 h φ
end

variable (c) in
structure LieStructureConstants : Prop where
  alt : ∀ (R : Type) [CommRing R] (x y : ι → R), complex_structure_intertwine_1 c R x *ᵥ y = -(complex_structure_intertwine_1 c R y *ᵥ x)
  exists_integral_commutator_expansion : ∀ (R : Type) [CommRing R] (x y : ι → R), complex_structure_intertwine_1 c R (complex_structure_intertwine_1 c R x *ᵥ y) = complex_structure_intertwine_1 c R x * complex_structure_intertwine_1 c R y - complex_structure_intertwine_1 c R y * complex_structure_intertwine_1 c R x
  nd : ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), (∀ x, (complex_structure_intertwine_1 c K x * complex_structure_intertwine_1 c K y).trace = 0) → y = 0
def lie_bracket_space_2 (_ : LieStructureConstants c) (R : Type) := ι → R
variable (h : LieStructureConstants c)
section
variable [Algebra ℚ R]
instance : LieRing (lie_bracket_space_2 h R) :=
  { (inferInstance : AddCommGroup (ι → R)) with
    bracket := fun x y => complex_structure_intertwine_1 c R x *ᵥ y
    add_lie := fun x y z => (congrArg (· *ᵥ z) ((vector_matrix_linear_map c R).map_add x y)).trans (add_mulVec _ _ _)
    lie_add := fun _ _ _ => mulVec_add _ _ _
    lie_self := fun x : ι → R => (smul_eq_zero_iff_right (two_ne_zero (α := ℚ))).1
      ((two_smul ℚ (complex_structure_intertwine_1 c R x *ᵥ x)).trans (add_eq_zero_iff_eq_neg.2 (h.alt R x x)))
    leibniz_lie := fun x y z : ι → R => show _ *ᵥ _ *ᵥ z = _ *ᵥ z + _ *ᵥ _ *ᵥ z by
      rw [h.exists_integral_commutator_expansion, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; exact (sub_add_cancel (G := ι → R) _ _).symm }
instance : LieAlgebra R (lie_bracket_space_2 h R) :=
  { (inferInstance : Module R (ι → R)) with lie_smul := fun _ _ _ => mulVec_smul _ _ _ }
instance : Module ℚ (lie_bracket_space_2 h R) := inferInstanceAs (Module ℚ (ι → R))
instance : Module.Finite R (lie_bracket_space_2 h R) := inferInstanceAs (Module.Finite R (ι → R))
include h in
theorem LieStructureConstants.exp_nilpotent_intertwining {x : ι → R} (n : IsNilpotent (complex_structure_intertwine_1 c R x)) (y) :
    exp (complex_structure_intertwine_1 c R x) * complex_structure_intertwine_1 c R y = complex_structure_intertwine_1 c R (exp (complex_structure_intertwine_1 c R x) *ᵥ y) * exp (complex_structure_intertwine_1 c R x) := by
  have e : ∀ v, exp (complex_structure_intertwine_1 c R x) *ᵥ v = exp (toLinAlgEquiv' (complex_structure_intertwine_1 c R x)) v := fun v => LinearMap.congr_fun (n.map_exp toLinAlgEquiv') v
  refine ext_iff_mulVec.2 fun z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, e]
  have q : (LieDerivation.ad R (lie_bracket_space_2 h R) x).toLinearMap = toLinAlgEquiv' (complex_structure_intertwine_1 c R x) := LieDerivation.coe_ad_apply_eq_ad_apply _
  have := ((LieDerivation.ad R (lie_bracket_space_2 h R) x).exp (q ▸ n.map toLinAlgEquiv')).map_lie y z
  have r := fun v => (LieDerivation.exp_map_apply (LieDerivation.ad R (lie_bracket_space_2 h R) x) (q ▸ n.map toLinAlgEquiv') v).trans
    (congrArg (fun f : End R (lie_bracket_space_2 h R) => exp f v) q)
  exact (r _).symm.trans (this.trans (congrArg₂ _ (r y) (r z)))
end
variable [CharZero k] [CharZero K]
include h
theorem LieStructureConstants.inj (x : ι → k) (e : complex_structure_intertwine_1 c k x = 0) : x = 0 := h.nd k x fun _ => by rw [e, mul_zero, trace_zero]
theorem LieStructureConstants.fderiv_chart_comp_symm (x : ι → k) : complex_structure_intertwine_1 c k x *ᵥ x = 0 := lie_self (L := lie_bracket_space_2 h k) x
theorem LieStructureConstants.continuous_symplectic_family_aux {x : ι → k} (n : IsNilpotent (complex_structure_intertwine_1 c k x)) : exp (complex_structure_intertwine_1 c k x) ∈ LocalSiegelChart k c := by
  let y : ι → has_prescribed_valuation_weights_1 k := algebraMap k[X] (has_prescribed_valuation_weights_1 k) X • algebraMap k (has_prescribed_valuation_weights_1 k) ∘ x
  have m : IsNilpotent (complex_structure_intertwine_1 c _ y) := by
    rw [complex_structure_intertwine_apply, map_smul, ← complex_structure_intertwine_apply, ← map_matrix_ad]; exact (n.map (algebraMap k (has_prescribed_valuation_weights_1 k)).mapMatrix).smul _
  refine ⟨_, m.isUnit_exp, h.exp_nilpotent_intertwining m, (m.map_exp (paired_compatibility_data k).toRingHom.mapMatrix).trans ?_, (m.map_exp (map_bilinear_expression k).toRingHom.mapMatrix).trans ?_⟩
  · rw [← IsNilpotent.exp_zero, ← (vector_matrix_linear_map c k).map_zero]
    exact congrArg _ ((map_matrix_ad _ _).trans (congrArg _ (funext fun i => (map_mul (paired_compatibility_data k) _ _).trans (by simp [algebra_map_eval_zero]))))
  · exact congrArg _ ((map_matrix_ad _ _).trans (congrArg _ (funext fun i => (map_mul (map_bilinear_expression k) _ _).trans (by simp [algebra_map_eval_one]))))
instance : IsKilling k (lie_bracket_space_2 h k) := ⟨eq_bot_iff.2 fun x a => h.nd k x fun y => by
  have := (killingForm_apply_apply k (lie_bracket_space_2 h k) y x).symm.trans ((LieIdeal.mem_killingCompl k _ _).1 a y trivial)
  rw [← trace_toLin'_eq, toLin'_mul]; exact this⟩
theorem LieStructureConstants.exists_diagonalizing_matrix [IsAlgClosed k] (𝔥 : Submodule k (ι → k)) (norm_bound_operator_action : ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, complex_structure_intertwine_1 c k a *ᵥ b = 0)
    (exists_spanning_field_generators : ∀ x, (∀ a ∈ 𝔥, complex_structure_intertwine_1 c k a *ᵥ x ∈ 𝔥) → x ∈ 𝔥) : ∃ (P P' : Matrix ι ι k) (d : 𝔥 → ι → k), P * P' = 1 ∧
      (∀ a, complex_structure_intertwine_1 c k a.1 * P = P * diagonal (d a)) ∧ ∀ i j, (∀ a, d a i = d a j) → i = j ∨ ∀ a, d a i = 0 := by
  let H : LieSubalgebra k (lie_bracket_space_2 h k) := ⟨𝔥, fun a b => (congrArg (· ∈ 𝔥) (norm_bound_operator_action _ a _ b)).mpr 𝔥.zero_mem⟩
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (norm_bound_operator_action _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => exists_spanning_field_generators y ((LieSubalgebra.mem_normalizer_iff' H y).1 m)) H.le_normalizer⟩
  obtain ⟨P, P', d, e, f⟩ := exists_simultaneous_diagonalization_1 (fun a : 𝔥 => complex_structure_intertwine_1 c k a.1) (fun a b => sub_eq_zero.1 (by
    rw [← h.exists_integral_commutator_expansion, norm_bound_operator_action _ a.2 _ b.2]; exact (vector_matrix_linear_map c k).map_zero)) fun a => IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := H) a.2
  refine ⟨P, P', d, e, f, fun i j q => or_iff_not_imp_right.2 fun z => by_contra fun n => ?_⟩
  have e' : ∀ j, P' *ᵥ Pᵀ j = Pi.single j 1 := fun j => funext fun a =>
    show (P' * P) a j = _ by rw [mul_eq_one_comm.1 e, Pi.single_apply]; rfl
  have m : ∀ l, (∀ a, d a i = d a l) → (Pᵀ l : lie_bracket_space_2 h k) ∈ rootSpace H fun a => d a i := fun l r =>
    weightSpace_le_genWeightSpace (lie_bracket_space_2 h k) _ ((mem_weightSpace (M := lie_bracket_space_2 h k) _ _).2 fun a => r a ▸ (mul_eq_mul_diagonal_iff _ _ _).1 (f a) l)
  have n0 : Pᵀ i ≠ 0 := fun p => by simpa [p] using congrFun (e' i) i
  have s := IsKilling.finrank_rootSpace_eq_one (H := H) ⟨fun a => d a i, fun p => n0 (p.le (m i fun _ => rfl))⟩
    fun p => z (congrFun p)
  obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, m i fun _ => rfl⟩ : rootSpace H fun a => d a i)
    fun p => n0 (congrArg Subtype.val p)).1 s ⟨_, m j q⟩
  have hu : u • Pᵀ i = Pᵀ j := congrArg Subtype.val hu
  have := congrFun (e' j) j
  rw [← hu, mulVec_smul, e'] at this
  simp [Ne.symm n] at this

end finite_scale_index.joint_observable_filtration
