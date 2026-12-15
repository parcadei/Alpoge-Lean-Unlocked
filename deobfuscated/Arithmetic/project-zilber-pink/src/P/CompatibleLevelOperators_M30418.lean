import P.ContDiffClmApplyOfContDiff_M74740
import P.ExistsRingModelOfGaloisRatFunc_M70898
import P.DotProductReflection_M48663
import P.ExistsSimpleLieAlgebraRealization_M66587

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A.K
open Matrix finite_scale_index.L finite_scale_index.Lie Complex finite_scale_index.LT.M
def CompatibleLevelOperators {k : ℕ} (M : transform_compatible k ℂ) : Prop := ∀ c ∈ spectrum ℂ M, ∀ c' ∈ spectrum ℂ M, ∀ z : ℤ, c - c' = z → z ≤ 1
section
open LieAlgebra LieSubalgebra
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}
theorem exists_finite_lie_basis [IsKilling ℂ 𝔤] (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (Basis (Fin r) H) := by
  classical
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  let g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.cartan_eq_lieSpan,
    by rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.span_ef, b.linInd.comp g g.injective,
    nondegenerate_iff_det_ne_zero.2 (by rw [det_submatrix_equiv_self]; exact nondegenerate_iff_det_ne_zero.1 b.nondegen),
    fun _ => b.sl2 _, fun _ _ => b.lie_h_h _ _, fun _ _ => b.lie_h_e _ _, fun _ _ => b.lie_h_f _ _,
    fun _ _ d => b.lie_e_f_ne _ _ (g.injective.ne d)⟩⟩⟩
variable (b : Basis (Fin r) H)
theorem prime_ideal_extension_step [IsKilling ℂ 𝔤] (x : H) (e : ∀ (c : ℂ) (y : 𝔤), y ≠ 0 → ⁅x.1, y⁆ = c • y → c ^ 3 = c) :
    ∃ μ, integer_weight_condition b.A μ ∧ (∀ i, ⁅x.1, b.e i⁆ = μ i • b.e i) ∧ (μ = 0 → ∀ y : 𝔤, ⁅x.1, y⁆ = 0) := by
  have k : ∀ c : ℂ, c ^ 3 = c → ∃ z : ℤ, |z| ≤ 1 ∧ c = z := fun c t => by
    rcases mul_eq_zero.1 (show c * (c * c - 1) = 0 by linear_combination t) with u | u
    exacts [⟨0, by simp, by simp [u]⟩, (mul_self_eq_one_iff.1 (sub_eq_zero.1 u)).elim (fun u => ⟨1, by simp, by simp [u]⟩)
      fun u => ⟨-1, by simp, by simp [u]⟩]
  have l : ∀ i, ⁅x.1, b.e i⁆ = b.baseSupp i x • b.e i := fun i => (b.baseSupp_apply_smul_e i x).symm
  choose μ m0 m using fun i => k _ (e _ _ (b.sl2 i).e_ne_zero (l i))
  refine ⟨μ, fun v t => ?_, fun i => by rw [l, m, Int.cast_smul_eq_zsmul], fun z y => (lieSpan_le (K := ⟨LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x.1),
    fun {u v} (s : ⁅x.1, u⁆ = 0) (t : ⁅x.1, v⁆ = 0) => show ⁅x.1, ⁅u, v⁆⁆ = 0 by rw [leibniz_lie, s, t]; simp⟩)).2 ?_
    (b.span_ef.ge (LieSubalgebra.mem_top y))⟩
  · obtain ⟨y, frame_residual, s⟩ := exists_nonzero_weight_vector b id t
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := k _ (e _ y frame_residual (s x))
    simp only [id, m] at determinant_product_equations_of_fintype
    rwa [show v ⬝ᵥ μ = z by rw [dotProduct]; exact_mod_cast determinant_product_equations_of_fintype]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (l i).trans (by simp [m, z])
    · exact (b.symm.baseSupp_apply_smul_e i x).symm.trans (by simp [m, z])
theorem exists_faithful_weight_representation [IsSimple ℂ 𝔤] (dyadic_quadratic_valuation_bound : uniform_valuative_condition) {ϖ : Fin r → ℤ} (w : is_admissible_weight b.A ϖ) : ∃ (k : ℕ) (ρ : 𝔤 →ₗ[ℂ] transform_compatible k ℂ),
    (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (∀ y, ρ y = 0 → y = 0) ∧
      ∀ x ∈ H, ∀ μ : Fin r → ℤ, (∀ i, ⁅x, b.e i⁆ = μ i • b.e i) → LieFactorIsomorphism b.A ϖ μ → CompatibleLevelOperators (ρ x) := by
  obtain ⟨s, ρ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := dyadic_quadratic_valuation_bound 𝔤 H r b ϖ w
  let φ := reindexAlgEquiv ℂ ℂ (Fintype.equivFin s)
  have exists_valuation_witnesses : ∀ P : (Fin r → ℤ) → (Fin r → ℤ) → Prop, (∀ p, P p p) → (∀ i (p q : s), ρ (b.e i) p q = 1 → q.1 = p.1 + Pi.single i 1 →
      P p q ∧ P q p) → ∀ m i, WeightReflectionOrbit b.A ϖ m → P (m + Pi.single i ((ϖ - m ᵥ* b.A) i)) m := fun P p1 p2 m i o => by
    have o' := (s1 _).2 (o.s m i)
    have t := fun (p q : s) e => p2 i p q (by rw [(mul_vec_eq_zero_of_det_ne_zero i).1, of_apply, if_pos e]) e
    rcases Int.abs_le_one_iff.1 (bounded_pow_mul_vec_of_unipotent w.2 o i) with k | k | k <;> rw [k] at o' ⊢
    exacts [by simpa using p1 m, (t ⟨m, (s1 m).2 o⟩ ⟨_, o'⟩ rfl).2, (t ⟨_, o'⟩ ⟨m, (s1 m).2 o⟩ (by simp [Pi.single_neg])).1]
  refine ⟨_, φ.toLinearMap ∘ₗ ρ, fun x y => show φ (ρ _) = φ (ρ x) * φ (ρ y) - φ (ρ y) * φ (ρ x) by rw [s2, map_sub, map_mul, map_mul], fun y z => ?_,
    fun x m μ e t c (u : c ∈ spectrum ℂ (φ (ρ x))) c' (u' : c' ∈ spectrum ℂ (φ (ρ x))) z v => ?_⟩
  · refine (LieSubmodule.mem_bot y).1 (((IsSimple.eq_bot_or_eq_top (R := ℂ) ⟨LinearMap.ker ρ, fun {u v} (t : ρ v = 0) =>
      (s2 u v).trans (by simp [t])⟩).resolve_right fun k => w.1 (funext fun i => ?_)).le (φ.map_eq_zero_iff.1 z))
    simpa using exists_valuation_witnesses Eq (fun _ => rfl) (fun j p q e => by
      rw [show ρ (b.e j) = 0 from k.ge (LieSubmodule.mem_top _)] at e; exact (zero_ne_one e).elim) 0 i .z
  have dg : (ρ x).IsDiag := by
    replace m : x ∈ Submodule.span ℂ (Set.range b.h) := (coe_lieSpan_eq_span_of_forall_lie_eq_zero (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact b.lie_h_h i j)).le (b.cartan_eq_lieSpan.le m)
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
    intro p q d
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, ← (b.sl2 j).lie_e_f, s2, (mul_vec_eq_zero_of_det_ne_zero j).2, (mul_vec_eq_zero_of_det_ne_zero j).1, Matrix.smul_apply, Matrix.sub_apply, mul_apply, mul_apply,
      Finset.sum_eq_zero fun t _ => ?_, Finset.sum_eq_zero fun t _ => ?_, sub_self, smul_zero]
    all_goals
      simp only [transpose_apply, of_apply]
      split_ifs with f g
      exacts [(d (Subtype.ext (by first | exact f.trans g.symm | exact add_right_cancel (f.symm.trans g)))).elim, mul_zero _,
        zero_mul _, zero_mul _]
  rw [AlgEquiv.spectrum_eq, ← dg.diagonal_diag, spectrum_diagonal] at u u'
  obtain ⟨p, rfl⟩ := u
  obtain ⟨q, rfl⟩ := u'
  have k : ∀ m, WeightReflectionOrbit b.A ϖ m → ∀ p : s, p.1 = m → ρ x p p + (m ⬝ᵥ μ : ℤ) = ρ x ⟨0, (s1 0).2 .z⟩ ⟨0, (s1 0).2 .z⟩ := fun m o => by
    induction o with
    | z => rintro ⟨_, _⟩ rfl; simp
    | s m i o ih =>
      refine fun p f => (exists_valuation_witnesses (fun m m' => ∀ p q : s, p.1 = m → q.1 = m' → ρ x p p + (m ⬝ᵥ μ : ℤ) = ρ x q q + (m' ⬝ᵥ μ : ℤ))
        (fun m p q f g => by rw [Subtype.ext (f.trans g.symm)]) (fun j p q f g => ?_) m i o p ⟨m, (s1 m).2 o⟩ f rfl).trans (ih _ rfl)
      have := congrFun₂ (s2 x (b.e j)) p q
      rw [e, map_zsmul, ← dg.diagonal_diag, Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, f, diag_apply,
        diag_apply, zsmul_one] at this
      constructor <;> rintro p' q' f' g' <;> rw [Subtype.ext f', Subtype.ext g', g, add_dotProduct, single_dotProduct] <;> push_cast
      exacts [by linear_combination -this, by linear_combination this]
  rw [show z = (q.1 - p.1) ⬝ᵥ μ from Int.cast_injective (α := ℂ) (by
    rw [sub_dotProduct, Int.cast_sub, ← v, diag_apply, diag_apply]
    linear_combination k _ ((s1 _).1 p.2) p rfl - k _ ((s1 _).1 q.2) q rfl)]
  exact t _ _ ((s1 _).1 q.2) ((s1 _).1 p.2)
end

variable {n r k : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} (P : ComplexVectorPairData L J E A ⊤)
theorem automorphy_factor_action (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) (i : Fin r) : B L (S σ.symm (-I • block_mem_lie_algebra_iff J)) (P.e i) = (P.μ σ i : ℂ) • P.e i ∧
    B L (S σ.symm (-I • block_mem_lie_algebra_iff J)) (P.f i) = -(P.μ σ i : ℂ) • P.f i := by
  have : ∀ (v : complex_coordinate_condition n ℂ) (m : ℤ), B L (block_mem_lie_algebra_iff J) (S σ v) = (I * m) • S σ v → B L (S σ.symm (-I • block_mem_lie_algebra_iff J)) v = (m : ℂ) • v := fun v m e => by
    rw [← symm_action_action σ v, ← action_map_binary_operation, map_smul, LinearMap.smul_apply, e, smul_smul, show -I * (I * m) = m by linear_combination -m * I_mul_I,
      map_smul_semilinear, map_intCast]
  exact ⟨this _ _ (con_105 P σ i), (this _ (-P.μ σ i) ((transformed_vector_eigenvalue P cm σ i).trans (by simp))).trans (by simp)⟩
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem abelian_range (cm : complex_matrix_function_condition E) (ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] transform_compatible k ℂ) (lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (B L x y)) (ne : ∀ i, ρ (P.e i) ≠ 0) {σ : InvariantTensorStabilizer}
    (u : P.μ σ ≠ 0) (e : ∀ σ, CompatibleLevelOperators (ρ (S σ (-I • block_mem_lie_algebra_iff J)))) : Ab A (Set.range P.μ) := by
  have t := exi_200 P
  have partial_derivative_relations : Bou_100 A (fun i => ρ (P.e i)) fun i => ρ (P.f i) := ⟨fun i j => by rw [lie, lie, t.he, map_smul, Int.cast_smul_eq_zsmul],
    fun i j => by rw [lie, lie, t.weighted_product_bound, map_smul, ← Int.cast_neg, Int.cast_smul_eq_zsmul], fun i j d => by rw [lie, t.lie_generators_eq_smul i j d, map_zero]⟩
  obtain ⟨l, analytic_at_of_local_condition, v, v0, q⟩ := partial_derivative_relations.wt (V := Fin k → ℂ) t.two ne ⟨0, P.operator_relations_of_anticommutation.2⟩ fun q =>
    ne _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have exists_ring_maps_with_nilpotent_images : ∀ σ, LieFactorIsomorphism A l (P.μ σ) := fun σ => by
    have a : ∀ i, ⁅(2 * I) • ρ (S σ.symm (-I • block_mem_lie_algebra_iff J)), ρ (P.e i)⁆ = (P.μ σ i * (2 * I)) • ρ (P.e i) ∧
        ⁅(2 * I) • ρ (S σ.symm (-I • block_mem_lie_algebra_iff J)), ρ (P.f i)⁆ = -(P.μ σ i * (2 * I)) • ρ (P.f i) := fun i => by
      rw [smul_lie, smul_lie, lie, lie, (automorphy_factor_action P cm σ i).1, (automorphy_factor_action P cm σ i).2, map_smul ρ, map_smul ρ]
      exact ⟨by module, by module⟩
    obtain ⟨c, w⟩ := integer_family_weight_condition.z (A := A) (l := l) a v0 q
    have k : ∀ m, WeightReflectionOrbit A l m → c / (2 * I) - (m ⬝ᵥ P.μ σ : ℤ) ∈ spectrum ℂ (ρ (S σ.symm (-I • block_mem_lie_algebra_iff J))) := fun m o => by
      obtain ⟨w, wei_121, -, f⟩ : integer_family_weight_condition (Fin k → ℂ) _ c A _ _ (P.μ σ) l m := by
        induction o with
        | z => exact w
        | s m i _ ih => exact ih.s partial_derivative_relations t.two ne a i
      have z : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      refine mem_spec_iff.2 ⟨w, wei_121, smul_right_injective _ z (((smul_mulVec _ _ _).symm.trans f).trans ?_)⟩
      beta_reduce
      rw [smul_smul, mul_sub, mul_div_cancel₀ _ z, mul_comm]
    exact fun m m' o o' => e _ _ (k m' o') _ (k m o) _ (by rw [sub_dotProduct, Int.cast_sub]; ring)
  exact ⟨l, ⟨analytic_at_of_local_condition, transpose_integer_weight P.operator_relations_of_anticommutation.1 u (exists_ring_maps_with_nilpotent_images σ)⟩, Set.forall_mem_range.2 exists_ring_maps_with_nilpotent_images⟩

end finite_scale_index.LT.A.K
