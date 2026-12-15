import P.ExistsInvolutiveOrthogonalComplement_M09712

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {N V Q : Submodule K (complex_coordinate_condition n K)} {z : complex_coordinate_condition n K}

theorem ad_span_le_iff : span_adjoint_action L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem ad_mem_iterate_succ (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (span_adjoint_action L N)^[k] V, ad L K x *ᵥ v ∈ (span_adjoint_action L N)^[k + 1] V :=
  ad_span_le_iff.1 (Function.iterate_succ_apply' _ k V).ge
theorem ad_mem_iterate (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (span_adjoint_action L N)^[k] V, ad L K z *ᵥ v ∈ (span_adjoint_action L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (ad_span_le_iff (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (exists_section_derivative_matrix z x w)).mpr (add_mem (ad_mem_iterate_succ k _ (h x a) w b) (ad_mem_iterate_succ k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem antitone_iterate_submodule (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (span_adjoint_action L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => ad_span_le_iff.2 fun x a v b => ad_span_le_iff.1 le_rfl x a v (l b)) (ad_span_le_iff.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem linear_map_mul_vec (φ : R →ₗ[K] K) (A : transform_compatible n K) (w : complex_coordinate_condition n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem ad_algebra_map (x : complex_coordinate_condition n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem mem_of_closed_of_elimination {y : complex_coordinate_condition n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (complex_coordinate_condition n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
include blo_104
theorem ad_nilpotent_of_orthogonal (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (ad_algebra_map z)).mp (is_nilpotent_of_trace_normalizer _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (complex_coordinate_condition n K)))).map (matrix_to_derivation_polynomial L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, ad_mul_vec_eq_commutator _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ad_algebra_map]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, tez_100, twm_100⟩ := killing_pairing_eq_trace_commutator blo_104 y
  rw [← tez_100]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((scaled_pairing_comm _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← linear_map_mul_vec, show scaled_mul_mem_filtration L R = (scaled_mul_mem_filtration L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [scaled_mul_mem_filtration]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [ad_mul_vec_eq_neg_swap, neg_mem_iff, ← linear_map_mul_vec, ← ad_algebra_map, ad_mul_vec_eq_neg_swap, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (killing_det_ne_zero (R := R) blo_104).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((twm_100 _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((scaled_pairing_comm u v).trans (dot_killing_mul_vec_eq_trace_2 v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact mem_of_closed_of_elimination (neg_mem v1) φ

theorem exists_ad_weight_decomposition {m : ℕ} (e : (span_adjoint_action L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : complex_coordinate_condition n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := K) blo_104
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (complex_coordinate_condition n K), (∀ k : ℕ, G (k + 1) = (span_adjoint_action L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((span_adjoint_action L N)^[k] N) :=
    ⟨fun j => if 0 < j then (span_adjoint_action L N)^[(j - 1).toNat] N else o ((span_adjoint_action L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have lift_compatibility_of_intertwining : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((span_adjoint_action L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have level_subgroup_of_matrix_and_polynomial : ∀ k : ℕ, G (k + 1 + 1) = (span_adjoint_action L N)^[k + 1] N := fun k => g1 (k + 1)
  have polynomial_bound_of_joint_filtration : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(level_subgroup_of_matrix_and_polynomial k).trans ((congrArg o (g2 (k + 1))).trans (ist_100 _)).symm, polynomial_bound_of_joint_filtration.trans ((congrArg o (g2 0)).trans (ist_100 _)).symm,
      (lift_compatibility_of_intertwining k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have ana_103 := antitone_iterate_submodule fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [level_subgroup_of_matrix_and_polynomial, g1]
      exact ana_103 k.le_succ
    · rw [polynomial_bound_of_joint_filtration, g2]
      exact fun z a => (def_101 _ z).2 fun x b => h x b z a
    · rw [lift_compatibility_of_intertwining, g2]
      exact fun z a => (def_101 _ z).2 fun x b => (def_101 _ z).1 a x (ana_103 k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [level_subgroup_of_matrix_and_polynomial, g1]
      exact ad_mem_iterate_succ k x a
    · rw [polynomial_bound_of_joint_filtration, g2]
      exact fun z b => ad_mul_vec_eq_neg_swap x z ▸ neg_mem (h' z ((def_101 _ z).1 b) x a)
    · rw [lift_compatibility_of_intertwining, g2]
      exact fun z b => (def_101 _ _).2 fun v c => neg_eq_zero.1 ((ad_skew_adjoint x v z).symm.trans ((def_101 _ z).1 b _ (ad_mem_iterate_succ k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (span_adjoint_action L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [ad_mul_vec_eq_neg_swap, neg_mem_iff]
      refine (ad_span_le_iff (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap, neg_mem_iff, eq_sub_of_add_eq (exists_section_derivative_matrix x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (def_101 _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := lie_filtration_of_orthogonality blo_104 G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact ad_mul_vec_eq_neg_swap x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, def_101]
    intro u v
    rw [← neg_eq_zero, ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, neg_dotProduct, neg_eq_zero]
    exact (def_101 _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((def_101 _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit blo_104
theorem lie_polynomial_identity : Lie.polynomial_identity_condition_1 := by
  rintro n L K _ _ ⟨J, blo_104⟩ U s - u
  obtain ⟨N, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩, homogeneous_relation_matrix⟩ := (wellFounded_gt (α := Submodule K (complex_coordinate_condition n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.ProductFieldAutomorphism L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
  obtain ⟨m, e⟩ := exists_iterate_eq_bot_of_nilpotent power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := K) blo_104
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_lie_stabilizer L N
  have l1 : N ≤ Q := fun x a => (definable_formula_exists_arrays x).2 (power_growth_estimate_of_le_pow x a)
  have exists_square_decomposition_of_quartic : N ≤ o Q := fun x a => (def_101 _ x).2 fun z b => (dot_killing_mul_vec_eq_trace_2 _ _).trans (trace_eq_zero_of_filtration_shift (fun k => (span_adjoint_action L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact ad_mem_iterate ((definable_formula_exists_arrays z).1 b) (fun _ _ => Submodule.mem_top) _ _ (ad_mem_iterate_succ k x a v c))
  have exi_119 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (def_101 _ _).2 fun w c =>
    neg_eq_zero.1 ((ad_skew_adjoint z w x).symm.trans ((def_101 _ x).1 b _ (bracket_quadratic_form_le z a w c)))
  have exists_affine_fourth_power_repr : Q ⊓ o Q = N := ((le_inf l1 exists_square_decomposition_of_quartic).eq_of_not_lt (homogeneous_relation_matrix _ ⟨n1.trans (le_inf l1 exists_square_decomposition_of_quartic), fun x a z b =>
    ⟨bracket_quadratic_form_le x a.1 z b.1, exi_119 x a.1 z b.2⟩, fun x a => ad_nilpotent_of_orthogonal blo_104 ((definable_formula_exists_arrays x).1 a.1) fun w c => (def_101 _ x).1 a.2 w ((definable_formula_exists_arrays w).2 c),
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (complex_coordinate_condition n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have shifted_commutator_sandwich_eq_zero := k Q fun z c => (definable_formula_exists_arrays _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (eight_mul_sq_le_add_three_cube g a b).ge t
        exact (eight_mul_sq_le_add_three_cube g a b).le ⟨_, (definable_formula_exists_arrays z).1 c x' t', SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a.2 z x'⟩
      rw [Submodule.map_inf _ i, shifted_commutator_sandwich_eq_zero, k _ fun x c => (def_101 _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := shifted_commutator_sandwich_eq_zero.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.2 e']
      exact (def_101 _ x).1 c z' t'⟩)).symm
  have count_le_succ_height_mul_pi : ∀ k, (span_adjoint_action L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => exists_affine_fourth_power_repr.le ⟨(definable_formula_exists_arrays v).2 fun x b => ad_mul_vec_eq_neg_swap v x ▸ neg_mem (c (ad_mem_iterate_succ k x b v a)),
        antitone_iterate_submodule (fun x b => exi_119 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := exists_ad_weight_decomposition blo_104 (e N) (fun x a z b => (def_101 _ z).1 (exists_square_decomposition_of_quartic b) x (l1 a)) fun z c =>
    (definable_formula_exists_arrays z).1 ((ist_100 Q).le ((def_101 _ z).2 fun x a => c x (count_le_succ_height_mul_pi m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ eight_mul_sq_le_add_three_cube g a b⟩

end finite_scale_index.L
