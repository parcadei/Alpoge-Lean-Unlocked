import P.PadicComplexValuation_M53575
import P.AdSpanLeIff_M13170
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A.K
open Matrix finite_scale_index.L Module Polynomial
open finite_scale_index.indexed_polynomial_row (polynomial_base wt projection_sum_smul_eq_self exists_spanning_field_generators is_lie_invariant exists_maximal_ideal_of_valuation)
open Algebra (adjoin)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {A M N : transform_compatible n K} {ψ : K → K} {V W I : polynomial_base n K} {a b c s h u v w x y z : complex_coordinate_condition n K}
  {μ : K} {p q r : ℤ → Prop}

def MultiplicativeBifiltration (A M : transform_compatible n K) (ψ : K → K) : Prop := ∀ μ v, A *ᵥ v = μ • v → M *ᵥ v = ψ μ • v
def ideal_tuple_condition (A : transform_compatible n K) : Prop := ∀ W : polynomial_base n K, (∀ (μ : K) v, A *ᵥ v = μ • v → v ∈ W) → ∀ v, v ∈ W
theorem polynomial_intertwine_of_linear (A : transform_compatible n K) (f : K[X]) : MultiplicativeBifiltration A (aeval A f) fun μ => f.eval μ := fun μ v e => by
  have : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  simp only [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]
theorem mem_spec_iff : μ ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem exists_bifiltration_of_centralizes (A : transform_compatible n K) (ψ : K → K) : ∃ M ∈ adjoin K {A}, MultiplicativeBifiltration A M ψ := by
  classical
  refine ⟨_, aeval_mem_adjoin_singleton K A (p := Lagrange.interpolate A.finite_spectrum.toFinset id ψ), fun μ v e => ?_⟩
  obtain rfl | d := eq_or_ne v 0
  · simp
  exact (polynomial_intertwine_of_linear A _ μ v e).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node ψ (Set.injOn_id _)
    ((Set.Finite.mem_toFinset _).2 (mem_spec_iff.2 ⟨v, d, e⟩))))
theorem exists_bifiltration_of_mem_adjoin (m : M ∈ adjoin K {A}) : ∃ ψ, MultiplicativeBifiltration A M ψ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  exact ⟨_, polynomial_intertwine_of_linear A f⟩
theorem ideal_tuple_condition.ext (d : ideal_tuple_condition A) (e : ∀ (μ : K) v, A *ᵥ v = μ • v → M *ᵥ v = N *ᵥ v) : M = N :=
  ext_iff_mulVec.2 (d (LinearMap.eqLocus M.mulVecLin N.mulVecLin) e)
theorem ideal_tuple_condition.reindex_bounded_family (d : ideal_tuple_condition A) (m : M ∈ adjoin K {A}) : ideal_tuple_condition M := fun W e => (exists_bifiltration_of_mem_adjoin m).elim fun _ k => d W fun μ v f => e _ v (k μ v f)
theorem ideal_tuple_condition.pow_mul_mem_of_span_mul_le (d : ideal_tuple_condition A) (e : MultiplicativeBifiltration A M ψ) : M ∈ adjoin K {A} := by
  obtain ⟨N, m, f⟩ := exists_bifiltration_of_centralizes A ψ
  rwa [d.ext fun μ v k => (e μ v k).trans (f μ v k).symm]
theorem trace_span_of_paired_scalars (m : M ∈ adjoin K {A}) (e : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, M *ᵥ v ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x k => rwa [show x = A from k]
  | algebraMap t => exact fun v k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem t k
  | add _ _ _ _ f g => exact fun v k => by rw [add_mulVec]; exact add_mem (f v k) (g v k)
  | mul _ _ _ _ f g => exact fun v k => by rw [← mulVec_mulVec]; exact f _ (g v k)
theorem mem_adjoin_singleton_trans (m : M ∈ adjoin K {A}) (k : N ∈ adjoin K {M}) : N ∈ adjoin K {A} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 m) k
theorem ideal_tuple_condition.exi_104 (d : ideal_tuple_condition A) (μ : K) : ∃ M ∈ adjoin K {A}, ∀ v, M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v := by
  obtain ⟨M, m, f⟩ := exists_bifiltration_of_centralizes A fun t => (t - μ)⁻¹
  refine ⟨M, m, d (LinearMap.eqLocus (M.mulVecLin ∘ₗ (A - μ • 1).mulVecLin ∘ₗ (A - μ • 1).mulVecLin) (A - μ • 1).mulVecLin)
    fun t v e => show M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v from ?_⟩
  have : (A - μ • 1) *ᵥ v = (t - μ) • v := by rw [sub_mulVec, smul_mulVec, one_mulVec, e, sub_smul]
  simp only [this, mulVec_smul, f t v e, smul_smul]
  rw [mul_self_mul_inv]
theorem ideal_tuple_condition.weighted_monomial_mem (d : ideal_tuple_condition A) : ∃ M ∈ adjoin K {A}, ∀ v, A *ᵥ (v - M *ᵥ A *ᵥ v) = 0 ∧ M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := by
  obtain ⟨M, m, f⟩ := d.exi_104 0
  have c : ∀ v, M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (.refl A)).eq]
  simp only [zero_smul, sub_zero] at f
  exact ⟨M, m, fun v => ⟨by rw [mulVec_sub, ← c, f, sub_self], c v⟩⟩
theorem ideal_tuple_condition.is_transcendence_basis_sum_elim (d : ideal_tuple_condition A) : ∃ (m : ℕ) (e : Basis (Fin m) K (complex_coordinate_condition n K)) (t : Fin m → K), ∀ i, A *ᵥ e i = t i • e i := by
  have k : ⊤ ≤ Submodule.span K {v | ∃ μ : K, A *ᵥ v = μ • v} := fun v _ => d _ (fun μ v e => Submodule.subset_span (by exact ⟨μ, e⟩)) v
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan k)
  choose t ht using fun i => Basis.ofSpan_subset k ⟨(Fintype.equivFin _).symm i, rfl⟩
  exact ⟨_, (Basis.ofSpan k).reindex (Fintype.equivFin _), t, fun i => by rw [Basis.reindex_apply]; exact ht i⟩
theorem trace_eq_sum_of_eigenbasis {m : ℕ} (e : Basis (Fin m) K (complex_coordinate_condition n K)) {t : Fin m → K} (k : ∀ i, A *ᵥ e i = t i • e i) : A.trace = ∑ i, t i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K e]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, k]
theorem nilpotent_iff_charpoly_eq_pow : IsNilpotent A ↔ A.charpoly = X ^ n :=
  ⟨fun k => by simpa [sub_eq_zero] using (isNilpotent_charpoly_sub_pow_of_isNilpotent k).eq_zero,
    fun k => ⟨n, by simpa [k] using A.aeval_self_charpoly⟩⟩
section
variable [IsAlgClosed K]
theorem determinant_prime_free_part (k : End.IsSemisimple (toLinAlgEquiv' A)) : ideal_tuple_condition A := fun W e _ =>
  (k.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v f => e μ v (End.mem_eigenspace_iff.1 f))) trivial
theorem ideal_tuple_of_separable_minpoly (k : (minpoly K A).Separable) : ideal_tuple_condition A := determinant_prime_free_part (End.isSemisimple_of_squarefree_aeval_eq_zero k.squarefree (by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]))
theorem exists_eigenvector_mem_invariant (e : ∀ v ∈ W, A *ᵥ v ∈ W) (m : w ∈ W) (d : w ≠ 0) : ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : K, A *ᵥ v = μ • v := by
  have : Nontrivial W := ⟨⟨⟨w, m⟩, 0, fun k => d (congrArg Subtype.val k)⟩⟩
  obtain ⟨μ, k⟩ := End.exists_eigenvalue (A.mulVecLin.restrict e)
  obtain ⟨v, f⟩ := k.exists_hasEigenvector
  exact ⟨v, v.2, fun z => f.2 (Subtype.ext z), μ, congrArg Subtype.val f.apply_eq_smul⟩
end

variable (L) in
def matrix_reindex_condition : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K := LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y) (fun x y z => by rw [ad_add_3, add_mulVec])
  (fun c x y => by rw [ad_smul_of_comm_ring, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
variable (L) in
def coordinate_bilinear_form : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K →ₗ[K] K := LinearMap.mk₂ K (fun x y => x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
  (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]
theorem coordinate_bilinear_form_comm (x y : complex_coordinate_condition n K) : coordinate_bilinear_form L x y = coordinate_bilinear_form L y x := scaled_pairing_comm x y
theorem weighted_pullback_transpose (x u v : complex_coordinate_condition n K) : coordinate_bilinear_form L (ad L K x *ᵥ u) v = -coordinate_bilinear_form L u (ad L K x *ᵥ v) := ad_skew_adjoint x u v
theorem ad_mul_vec_eq_zero_symm (e : ad L K x *ᵥ y = 0) : ad L K y *ᵥ x = 0 := by rw [ad_mul_vec_eq_neg_swap, e, neg_zero]
theorem ad_commute_of_bracket_eq_zero (e : ad L K x *ᵥ y = 0) : Commute (ad L K x) (ad L K y) := sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, e, ad_zero_2])
theorem bilinear_form_eq_zero_of_commuting_nilpotent (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K y)) : coordinate_bilinear_form L x y = 0 :=
  (dot_killing_mul_vec_eq_trace_2 x y).trans (isNilpotent_trace_of_isNilpotent ((ad_commute_of_bracket_eq_zero e).isNilpotent_mul_left k)).eq_zero
variable (L h p) in
def BoundedCentralizerWitness : polynomial_base n K := ⨆ i, ⨆ _ : p i, wt L h i
theorem mem_weight_space_of_eigenvector {i : ℤ} (k : p i) (e : ad L K h *ᵥ v = (i : K) • v) : v ∈ BoundedCentralizerWitness L h p :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (End.mem_eigenspace_iff.2 e))
theorem constant_of_local_ad_invariance (W : polynomial_base n K) (e : ∀ i, p i → ∀ v, ad L K h *ᵥ v = (i : K) • v → v ∈ W) (m : v ∈ BoundedCentralizerWitness L h p) : v ∈ W :=
  (show BoundedCentralizerWitness L h p ≤ W from iSup_le fun i => iSup_le fun k v f => e i k v (End.mem_eigenspace_iff.1 f)) m
theorem centralizer_witness_mono (e : ∀ i, p i → q i) (m : v ∈ BoundedCentralizerWitness L h p) : v ∈ BoundedCentralizerWitness L h q := constant_of_local_ad_invariance (BoundedCentralizerWitness L h q) (fun i k _ f => mem_weight_space_of_eigenvector (e i k) f) m
theorem sub_mem_of_ad_mem : v ∈ projection_sum_smul_eq_self L h ↔ v ∈ BoundedCentralizerWitness L h fun _ => True := by
  rw [show projection_sum_smul_eq_self L h = BoundedCentralizerWitness L h fun _ => True from iSup_congr fun i => (iSup_pos (f := fun _ : True => wt L h i) trivial).symm]
theorem mem_centralizer_witness_univ (f : projection_sum_smul_eq_self L h = ⊤) (v : complex_coordinate_condition n K) : v ∈ BoundedCentralizerWitness L h fun _ => True := sub_mem_of_ad_mem.1 (by rw [f]; trivial)
theorem ad_mul_vec_eq_weight_smul {k : ℤ} (e : ∀ i, p i → i = k) (m : v ∈ BoundedCentralizerWitness L h p) : ad L K h *ᵥ v = (k : K) • v :=
  End.mem_eigenspace_iff.1 (constant_of_local_ad_invariance (wt L h k) (fun i t _ f => End.mem_eigenspace_iff.2 (by rw [← e i t]; exact f)) m)
theorem ad_mul_vec_eq_zero (e : ∀ i, p i → i = 0) (m : v ∈ BoundedCentralizerWitness L h p) : ad L K h *ᵥ v = 0 := by simpa using ad_mul_vec_eq_weight_smul e m
theorem mem_centralizer_of_ad_zero (k : p 0) (e : ad L K h *ᵥ v = 0) : v ∈ BoundedCentralizerWitness L h p := mem_weight_space_of_eigenvector k (by simpa using e)
theorem bilinear_mem_of_weight_spaces_1 {T : Type} [AddCommGroup T] [Module K T] (β : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K →ₗ[K] T) (W : Submodule K T) (e : ∀ i j x y, p i → q j →
    ad L K h *ᵥ x = (i : K) • x → ad L K h *ᵥ y = (j : K) • y → β x y ∈ W) (m : x ∈ BoundedCentralizerWitness L h p) (m' : y ∈ BoundedCentralizerWitness L h q) : β x y ∈ W :=
  constant_of_local_ad_invariance (W.comap (β.flip y)) (fun i k x f => constant_of_local_ad_invariance (W.comap (β x)) (fun j t y g => e i j x y k t f g) m') m
theorem bracket_mem_weight_space (e : ∀ i j, p i → q j → r (i + j)) (m : x ∈ BoundedCentralizerWitness L h p) (m' : y ∈ BoundedCentralizerWitness L h q) : ad L K x *ᵥ y ∈ BoundedCentralizerWitness L h r :=
  bilinear_mem_of_weight_spaces_1 (matrix_reindex_condition L) _ (fun i j x y k t f g => mem_weight_space_of_eigenvector (e i j k t) (show ad L K h *ᵥ ad L K x *ᵥ y = _ • ad L K x *ᵥ y by
    rw [exists_section_derivative_matrix, f, g, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])) m m'
variable [CharZero K]
theorem pairing_eq_zero_of_weight_gap (e : ∀ i j, p i → q j → i + j ≠ 0) (m : x ∈ BoundedCentralizerWitness L h p) (m' : y ∈ BoundedCentralizerWitness L h q) : coordinate_bilinear_form L x y = 0 :=
  bilinear_mem_of_weight_spaces_1 (coordinate_bilinear_form L) ⊥ (fun i j x y k t f g => mul_left_cancel₀ (Int.cast_ne_zero.2 (e i j k t)) (by
    have := weighted_pullback_transpose (L := L) h x y
    rw [f, g, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    push_cast; linear_combination this)) m m'
variable (L h p) in
theorem proj_comp_smul_add : ∃ M ∈ adjoin K {ad L K h}, ∀ q, ∀ v ∈ BoundedCentralizerWitness L h q,
    M *ᵥ v ∈ BoundedCentralizerWitness L h (fun i => q i ∧ p i) ∧ v - M *ᵥ v ∈ BoundedCentralizerWitness L h fun i => q i ∧ ¬ p i := by
  classical
  obtain ⟨M, m, f⟩ := exists_bifiltration_of_centralizes (ad L K h) fun μ => if ∃ i : ℤ, p i ∧ μ = i then 1 else 0
  refine ⟨M, m, fun q v => constant_of_local_ad_invariance ((BoundedCentralizerWitness L h fun i => q i ∧ p i).comap M.mulVecLin ⊓ (BoundedCentralizerWitness L h fun i => q i ∧ ¬ p i).comap
    (.id - M.mulVecLin)) fun i k v e => ?_⟩
  simp only [Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [f _ v e]
  by_cases t : p i
  · simp only [if_pos (⟨i, t, rfl⟩ : ∃ j : ℤ, p j ∧ (i : K) = j), one_smul, sub_self]
    exact ⟨mem_weight_space_of_eigenvector ⟨k, t⟩ e, zero_mem _⟩
  · simp only [if_neg fun (⟨j, g, g'⟩ : ∃ j : ℤ, p j ∧ (i : K) = j) => t (Int.cast_injective g' ▸ g), zero_smul, sub_zero]
    exact ⟨zero_mem _, mem_weight_space_of_eigenvector ⟨k, t⟩ e⟩
theorem coordinate_eq_zero_of_single_mem_span (f : projection_sum_smul_eq_self L h = ⊤) (nd : ∀ x ∈ V, (∀ y ∈ V, coordinate_bilinear_form L x y = 0) → x = 0) (e : ∀ v ∈ V, ad L K h *ᵥ v ∈ V) (m : z ∈ V)
    (k : ∀ y ∈ V, y ∈ BoundedCentralizerWitness L h (fun i => ¬ p (-i)) → coordinate_bilinear_form L z y = 0) : z ∈ BoundedCentralizerWitness L h p := by
  obtain ⟨M, m1, dot_product_singleton_words⟩ := proj_comp_smul_add L h p
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := proj_comp_smul_add L h fun i => ¬ p (-i)
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := dot_product_singleton_words _ z (mem_centralizer_witness_univ f z)
  rw [sub_eq_zero.1 (nd _ (sub_mem m (trace_span_of_paired_scalars m1 e z m)) fun y t => ?_)]
  · exact centralizer_witness_mono (fun _ => And.right) map_zeta_ratio_inv_action
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := power_growth_estimate_of_le_pow _ y (mem_centralizer_witness_univ f y)
  rw [← sub_add_cancel y (N *ᵥ y), map_add, pairing_eq_zero_of_weight_gap (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) determinant_product_equations_of_fintype y2,
    map_sub, LinearMap.sub_apply, k _ (trace_span_of_paired_scalars n1 e y t) (centralizer_witness_mono (fun _ => And.right) mixed_anticommutator_eq_scaled_delta),
    pairing_eq_zero_of_weight_gap (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) map_zeta_ratio_inv_action mixed_anticommutator_eq_scaled_delta, sub_self, add_zero]
theorem eventually_eigenspace_eq_bot {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P] (T : End K P) :
    ∃ k : ℕ, ∀ i : ℤ, k ≤ i.natAbs → T.eigenspace i = ⊥ := by
  obtain ⟨k, e⟩ := ((T.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  exact ⟨k + 1, fun i t => by_contra fun g => by have := e ⟨i, End.hasEigenvalue_iff.2 g, rfl⟩; omega⟩
variable (L x y) in
def con_103 : Prop := ∀ (m : ℕ) (ρ : complex_coordinate_condition n K →ₗ[K] transform_compatible m K), (∀ u v, ρ (Lie.exists_integral_commutator_expansion L K u v) = ρ u * ρ v - ρ v * ρ u) →
  (ρ x).charpoly = (ρ y).charpoly
omit [CharZero K] in
theorem con_103.trans (e : con_103 L x y) (f : con_103 L y z) : con_103 L x z := fun m ρ k => (e m ρ k).trans (f m ρ k)
omit [CharZero K] in
theorem con_103.symm (e : con_103 L x y) : con_103 L y x := fun m ρ k => (e m ρ k).symm
omit [CharZero K] in
theorem con_103.ad (e : con_103 L x y) : (ad L K x).charpoly = (ad L K y).charpoly := e n (matrix_to_derivation_polynomial L K) ad_mul_vec_eq_commutator
theorem congruent_of_difference_mem_positive_part (m : x ∈ BoundedCentralizerWitness L h (0 ≤ ·)) (m' : y - x ∈ BoundedCentralizerWitness L h (· > 0)) : con_103 L y x := fun k ρ e => by
  obtain ⟨G, g1, g2, l, lift_compatibility_of_intertwining⟩ : ∃ G : ℤ → Submodule K (transform_compatible k K), (∀ (i j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ G i) ∧
      (∀ i (W : Submodule K (transform_compatible k K)), (∀ (j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ W) → ∀ ⦃X⦄, X ∈ G i → X ∈ W) ∧
      ∃ l : ℕ, G l ≤ ⊥ := ⟨fun i => ⨆ j, ⨆ _ : i ≤ j, End.eigenspace (LinearMap.mulLeft K (ρ h) - LinearMap.mulRight K (ρ h)) j,
    fun i j X t f => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem t (End.mem_eigenspace_iff.2 f)),
    fun i W t => SetLike.le_def.1 (iSup_le fun j => iSup_le fun f X g => t j X f (End.mem_eigenspace_iff.1 g)),
    (eventually_eigenspace_eq_bot _).imp fun l t => iSup₂_le fun j f => (t j (by omega)).le⟩
  have level_subgroup_of_matrix_and_polynomial : ∀ i j, ∀ X ∈ G i, ∀ Y ∈ G j, X * Y ∈ G (i + j) := fun i j X f Y g => g2 i ((G (i + j)).comap (LinearMap.mulRight K Y))
    (fun i' X t f => g2 j ((G (i + j)).comap (LinearMap.mulLeft K X)) (fun j' Y t' g => g1 _ (i' + j') (X * Y) (add_le_add t t') (by
      rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← f, ← g]; noncomm_ring)) g) f
  have polynomial_bound_of_joint_filtration : ∀ i, ∀ v ∈ BoundedCentralizerWitness L h (i ≤ ·), ρ v ∈ G i := fun i v => constant_of_local_ad_invariance ((G i).comap ρ) fun j t v f =>
    g1 i j _ t (by rw [← e, Lie.exists_integral_commutator_expansion, f, map_smul])
  have determinant_bounds_of_local_subgroups : 1 ∈ G 0 := g1 0 0 1 le_rfl (by simp)
  refine eq_of_infinite_eval_eq _ _ ((ρ x).finite_spectrum.infinite_compl.mono fun t f => ?_)
  have f' : IsUnit (t • 1 - ρ x) := Algebra.algebraMap_eq_smul_one (A := transform_compatible k K) t ▸ spectrum.notMem_iff.1 f
  obtain ⟨⟨Y, mixed_anticommutator_eq_scaled_delta⟩, y2⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft K (t • 1 - ρ x)).restrict (p := G 1) (q := G 1)
    fun Y g => level_subgroup_of_matrix_and_polynomial 0 1 _ (sub_mem ((G 0).smul_mem t determinant_bounds_of_local_subgroups) (polynomial_bound_of_joint_filtration 0 x m)) Y g) (fun Y Z g => Subtype.ext (f'.mul_left_cancel
      (congrArg Subtype.val g))) ⟨_, polynomial_bound_of_joint_filtration 1 _ m'⟩
  replace y2 : (t • 1 - ρ x) * Y = ρ (y - x) := congrArg Subtype.val y2
  have h_le_4472 : ∀ j : ℕ, Y ^ j ∈ G j := fun j => by
    induction j with
    | zero => exact determinant_bounds_of_local_subgroups
    | succ j ih => rw [pow_succ]; exact level_subgroup_of_matrix_and_polynomial _ _ _ ih _ mixed_anticommutator_eq_scaled_delta
  have distinguished_value_2 := congrArg (eval 1) (nilpotent_iff_charpoly_eq_pow.1 ⟨l, lift_compatibility_of_intertwining (h_le_4472 l)⟩)
  rw [eval_charpoly, map_one, eval_pow, eval_X, one_pow] at distinguished_value_2
  rw [Set.mem_setOf, eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_one (t • 1 - ρ x).det, ← distinguished_value_2, ← det_mul,
    mul_sub, y2, mul_one, map_sub, sub_sub, add_sub_cancel]
theorem is_nilpotent_ad_of_positive_weight (m : y ∈ BoundedCentralizerWitness L h (· > 0)) : IsNilpotent (ad L K y) :=
  nilpotent_iff_charpoly_eq_pow.2 ((congruent_of_difference_mem_positive_part (zero_mem _) (by rwa [sub_zero])).ad.trans (nilpotent_iff_charpoly_eq_pow.1 (by rw [ad_zero_2]; exact .zero)))
omit [CharZero K] in
theorem minimal_engel_le_of_mem (s : Lie.Sub L V) (k : ∀ x ∈ V, IsNilpotent (ad L K x)) (e : ∀ x ∈ V, ad L K z *ᵥ x ∈ V) (m : x ∈ V) : coordinate_bilinear_form L z x = 0 := by
  obtain ⟨l, f⟩ := exists_iterate_eq_bot_of_nilpotent s k
  exact (dot_killing_mul_vec_eq_trace_2 _ _).trans (trace_eq_zero_of_filtration_shift (fun k => (span_adjoint_action L V)^[k] ⊤) rfl (f ⊤) fun k v c => by
    rw [← mulVec_mulVec]; exact ad_mem_iterate e (fun _ _ => Submodule.mem_top) _ _ (ad_mem_iterate_succ k x m v c))

variable {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
include blo_104
theorem eq_zero_of_all_row_pairings_zero (e : ∀ y, coordinate_bilinear_form L x y = 0) : x = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero blo_104) (funext fun i => by
  have := (coordinate_bilinear_form_comm (Pi.single i 1) x).trans (e _)
  rwa [show coordinate_bilinear_form L _ x = _ from single_dotProduct _ _ i, one_mul] at this)
theorem adjoint_kernel_of_mem_adjoin (m : ad L K s ∈ adjoin K {ad L K b}) (e : ad L K b *ᵥ y = 0) : ad L K s *ᵥ y = 0 := eq_zero_of_ad_eq_zero blo_104 (by
  rw [ad_mul_vec_eq_commutator, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (ad_commute_of_bracket_eq_zero e).symm).eq, sub_self])
theorem invariant_subspace_reduction (s : Lie.Sub L V) (u : ∀ x ∈ V, IsNilpotent (ad L K x)) : ∃ h, projection_sum_smul_eq_self L h = ⊤ ∧ V ≤ BoundedCentralizerWitness L h (· > 0) ∧
    ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → z ∈ BoundedCentralizerWitness L h (0 ≤ ·) := by
  obtain ⟨N, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩, homogeneous_relation_matrix⟩ := (wellFounded_gt (α := polynomial_base n K)).has_min {N | V ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N}
    ⟨V, le_rfl, s, u, fun _ => id⟩
  obtain ⟨m, e⟩ := exists_iterate_eq_bot_of_nilpotent power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := K) blo_104
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_lie_stabilizer L N
  have l1 : N ≤ Q := fun x a => (definable_formula_exists_arrays x).2 (power_growth_estimate_of_le_pow x a)
  have exists_square_decomposition_of_quartic : N ≤ o Q := fun x a => (def_101 _ x).2 fun z b => minimal_engel_le_of_mem power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power ((definable_formula_exists_arrays z).1 b) a
  have exi_119 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (def_101 _ _).2 fun w c =>
    neg_eq_zero.1 ((ad_skew_adjoint z w x).symm.trans ((def_101 _ x).1 b _ (bracket_quadratic_form_le z a w c)))
  have exists_affine_fourth_power_repr : Q ⊓ o Q = N := ((le_inf l1 exists_square_decomposition_of_quartic).eq_of_not_lt (homogeneous_relation_matrix _ ⟨n1.trans (le_inf l1 exists_square_decomposition_of_quartic), fun x a z b =>
    ⟨bracket_quadratic_form_le x a.1 z b.1, exi_119 x a.1 z b.2⟩, fun x a => ad_nilpotent_of_orthogonal blo_104 ((definable_formula_exists_arrays x).1 a.1) fun w c => (def_101 _ x).1 a.2 w ((definable_formula_exists_arrays w).2 c),
    fun z a x b => ⟨bracket_quadratic_form_le z ((definable_formula_exists_arrays z).2 (eight_mul_sq_le_add_three_cube z a)) x b.1, exi_119 z ((definable_formula_exists_arrays z).2 (eight_mul_sq_le_add_three_cube z a)) x b.2⟩⟩)).symm
  have count_le_succ_height_mul_pi : ∀ k, (span_adjoint_action L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => exists_affine_fourth_power_repr.le ⟨(definable_formula_exists_arrays v).2 fun x b => ad_mul_vec_eq_neg_swap v x ▸ neg_mem (c (ad_mem_iterate_succ k x b v a)),
        antitone_iterate_submodule (fun x b => exi_119 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := exists_ad_weight_decomposition blo_104 (e N) (fun x a z b => (def_101 _ z).1 (exists_square_decomposition_of_quartic b) x (l1 a)) fun z c =>
    (definable_formula_exists_arrays z).1 ((ist_100 Q).le ((def_101 _ z).2 fun x a => c x (count_le_succ_height_mul_pi m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun z a => coordinate_eq_zero_of_single_mem_span (V := ⊤) h1 (fun x _ k => eq_zero_of_all_row_pairings_zero blo_104 fun y => k y trivial) (fun _ _ => trivial) trivial
    fun y _ k => minimal_engel_le_of_mem power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power (eight_mul_sq_le_add_three_cube z a) (h2.ge (centralizer_witness_mono (q := (· > 0)) (fun i t => by omega) k))⟩
theorem congruent_of_commuting_nilpotent_difference (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K (y - x))) : con_103 L y x := by
  have z : ∀ w, ad L K w *ᵥ (y - x) = 0 → ∀ v ∈ K ∙ (y - x), ad L K w *ᵥ v ∈ K ∙ (y - x) := fun w f v g => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 g
    rw [mulVec_smul, f, smul_zero]; exact zero_mem _
  obtain ⟨h, -, h2, h3⟩ := invariant_subspace_reduction blo_104 (V := K ∙ (y - x)) (fun w f => z w (by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_self_1, smul_zero])) fun w f => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [ad_smul_of_comm_ring]; exact k.smul t
  exact congruent_of_difference_mem_positive_part (h3 x (z x (by rw [mulVec_sub, e, ad_mul_vec_self_1, sub_self]))) (h2 (Submodule.mem_span_singleton_self _))

end finite_scale_index.LT.A.K
