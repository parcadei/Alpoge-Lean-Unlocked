import P.ExistsNonzeroMaximalMinor_M40721
import P.ExistsBoundedLocalIdealExpansion_M16529

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g c : ℕ}

structure CompatibleSelfAdjointProjection (Ω : Matrix (Fin g) (Fin g) ℂ) (e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space
    (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, period_vector Ω (e a) = N *ᵥ period_vector Ω a
  adjoint : ∀ a b, real_pairing (e a) b = real_pairing a (e b)
  idempotent : ∀ a, e (e a) = e a

structure PeriodMapCompatibility (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ)
    (T : period_coordinate_space (Fin c) →ₗ[ℝ] period_coordinate_space (Fin g)) :
    Prop where
  exi_130 : is_period_matrix Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, period_vector Ω (T a) = A *ᵥ period_vector Ω' a
  form : ∀ a b, real_pairing (T a) (T b) = real_pairing a b
  integral : ∀ a l, T a = period_lattice_vector l → ∃ l', a = period_lattice_vector l'

def finite_place_lattice (g : ℕ) : AddSubgroup (period_coordinate_space (Fin g)) :=
  (AddMonoidHom.mk' period_lattice_vector period_lattice_vector_add).range

def period_subgroup_transform (Λ : AddSubgroup (period_coordinate_space (Fin g))) : AddSubgroup (period_coordinate_space (Fin g)) where
  carrier := {b | derivation_coordinate_condition Λ b}
  add_mem' := derivation_coordinate_condition.add
  zero_mem' _ _ := ⟨0, by simp [real_pairing]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [real_pairing_neg_left, e, Int.cast_neg]⟩

def integer_matrix_condition_5 : Prop :=
  ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (period_coordinate_space (Fin g)))
  (S : Set (period_coordinate_space (Fin g) → ℂ)), is_period_matrix Ω → Even N → N ≠ 0 →
    (∀ F ∈ S, Wei_100 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, CompatibleSelfAdjointProjection Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (polynomial_level_bound g N ^ 2).factorial • (x - e x) = (N : ℝ) • period_lattice_vector l

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} {T : period_coordinate_space (Fin c) →ₗ[ℝ] period_coordinate_space
    (Fin g)} {Λ : AddSubgroup (period_coordinate_space (Fin g))}

theorem DifferentiablePointGerm.homogeneous_smul_eq_zero {k : ℝ} {F : period_coordinate_space (Fin g) → ℂ} (hF : period_transformation_law Ω k F)
    {v w : period_coordinate_space (Fin g)}
    (hw : period_vector Ω w = Complex.I • period_vector Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) :
      F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have ana_103 : AnalyticOnNhd ℂ (fun z : ℂ => f (z • period_vector Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • period_vector Ω v) = 0 := fun s => by
    have := zero s
    rw [h, period_map_real_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := ana_103.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, period_map_real_smul, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem period_vector_real_part (a : period_coordinate_space (Fin g)) (i : Fin g) :
    (period_vector Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [period_vector, complexify_vector_1, mulVec, dotProduct]

private theorem period_vector_imaginary_part (a : period_coordinate_space (Fin g)) (i : Fin g) :
    (period_vector Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [period_vector, complexify_vector_1, mulVec, dotProduct]

private theorem period_real_imag_equations {a b : period_coordinate_space (Fin g)}
    (h : period_vector Ω b = Complex.I • period_vector Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← period_vector_real_part, h, Pi.neg_apply, ← period_vector_imaginary_part]; simp,
    funext fun i => by rw [← period_vector_imaginary_part, h, ← period_vector_real_part]; simp⟩

private theorem real_pairing_eq_imag_sum (h : is_period_matrix Ω) {a b x y : period_coordinate_space
    (Fin g)} (hb : period_vector Ω b = Complex.I • period_vector Ω a)
    (hy : period_vector Ω y = Complex.I • period_vector Ω x) :
    real_pairing b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [real_pairing, (period_real_imag_equations hy).2, eq_sub_of_add_eq' (period_real_imag_equations hb).1,
    sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem real_pairing_complex_structure_symmetry (h : is_period_matrix Ω) {a b x y : period_coordinate_space
    (Fin g)} (hb : period_vector Ω b = Complex.I • period_vector Ω a)
    (hy : period_vector Ω y = Complex.I • period_vector Ω x) :
      real_pairing b x = real_pairing y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [real_pairing_eq_imag_sum h hb hy, real_pairing_eq_imag_sum h hy hb, s b.1,
    s x.1]

private theorem eq_zero_of_period_pairing_zero (h : is_period_matrix Ω) {a b : period_coordinate_space (Fin g)}
    (hb : period_vector Ω b = Complex.I • period_vector Ω a)
    (zero : real_pairing b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun eva_108 => (h.2.dotProduct_mulVec_pos eva_108).not_ge hu
  rw [real_pairing_eq_imag_sum h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (period_real_imag_equations hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def period_bilinear_form (g : ℕ) : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g)) :=
  LinearMap.mk₂ ℝ real_pairing real_pairing_add_left_2 real_pairing_smul_left_2
    real_pairing_add_right_2 real_pairing_smul_right

private theorem period_form_eq_pairing (a b : period_coordinate_space (Fin g)) : period_bilinear_form g a b = real_pairing a b := rfl

theorem exists_compatible_projection (h : is_period_matrix Ω) (W : Submodule ℝ (period_coordinate_space (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, period_vector Ω w = Complex.I • period_vector Ω v → w ∈ W) :
      ∃ e, CompatibleSelfAdjointProjection Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have blo_104 : ∀ a, period_vector Ω (P.symm (Complex.I • P a)) = Complex.I • period_vector Ω a :=
    fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (period_bilinear_form g).IsRefl := fun a b hab => by
    rw [period_form_eq_pairing] at hab ⊢
    rw [real_pairing_skew, hab, neg_zero]
  have hc : IsCompl W ((period_bilinear_form g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (eq_zero_of_period_pairing_zero h (blo_104 x) (hx ⟨_, hW x x.2 _ (blo_104 x)⟩)))
  have der_100 :
    ∀ y ∈ (period_bilinear_form g).orthogonal W, P.symm (Complex.I • P y) ∈ (period_bilinear_form g).orthogonal W :=
    fun y hy w hw => by
      rw [period_form_eq_pairing, real_pairing_skew, real_pairing_complex_structure_symmetry h (blo_104 y) (blo_104 w),
        neg_eq_zero]
      exact hy _ (hW w hw _ (blo_104 w))
  obtain ⟨e, left, right⟩ : ∃ e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (period_bilinear_form g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (period_bilinear_form g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, wed_100, rfl⟩ := split x
    rwa [map_add, left u hu, right v wed_100, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, wed_100, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v wed_100,
      left _ (hW u hu _ (blo_104 u)), right _ (der_100 v wed_100), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, wed_100, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v wed_100, left u' hu', right v' hv', add_zero, add_zero,
      real_pairing_add_left_2,
      real_pairing_add_right_2, real_pairing_skew u' v,
        show real_pairing u v' = 0 from hv' u hu, show real_pairing u' v = 0 from wed_100 u' hu',
      neg_zero]

theorem CompatibleSelfAdjointProjection.one_sub_block_diagonal (h : CompatibleSelfAdjointProjection Ω e) : CompatibleSelfAdjointProjection Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, period_vector_add, period_vector_neg, hA,
      sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← period_form_eq_pairing, ← period_form_eq_pairing] at this ⊢
    simp [this]

private theorem period_lattice_vector_sub (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    period_lattice_vector (l - l') = period_lattice_vector l - period_lattice_vector l' := by
  ext <;> simp [period_lattice_vector]

private theorem exists_multiple_near_period_lattice (w : period_coordinate_space (Fin g)) {U : Set (period_coordinate_space (Fin g))}
    (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - period_lattice_vector l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ n, n • w - period_lattice_vector (F n) ∈ Metric.closedBall (0 : period_coordinate_space (Fin g)) 1 :=
    fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : period_coordinate_space (Fin g)) 1).tendsto_subseq norm_sq_mul_pow_le_sum_of_squares
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [period_lattice_vector_sub, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem CompatibleSelfAdjointProjection.monic_specialization_bound (h : CompatibleSelfAdjointProjection Ω e)
    (discrete : ∀ K, IsCompact K →
      {y ∈ K | ∃ l, y = period_lattice_vector l - e (period_lattice_vector l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (period_lattice_vector l) = period_lattice_vector l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : period_coordinate_space (Fin g)), ∀ w, e w = w → ∀ l,
    w - period_lattice_vector l ∈ U → e (period_lattice_vector l) = period_lattice_vector l := by
    have fin := (discrete _ (isCompact_closedBall (0 : period_coordinate_space (Fin g)) 1)).subset
      (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds
        (0 : period_coordinate_space (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra eva_108
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => eva_108 (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = period_lattice_vector l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ :=
      exists_multiple_near_period_lattice (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • period_lattice_vector l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = period_lattice_vector l}
  have small : ∀ᶠ x in 𝓝 (0 : period_coordinate_space (Fin g)), ∀ w ∈ b, |period_bilinear_form g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (period_bilinear_form g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
  have theta_addition_condition_of_plane_curve : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (period_lattice_vector l) = period_lattice_vector l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := exists_multiple_near_period_lattice (e (period_lattice_vector l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (period_lattice_vector l)) = n • e (period_lattice_vector l) := by
      rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (period_lattice_vector l) - period_lattice_vector l') = n • e
      (period_lattice_vector l) - period_lattice_vector l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b,
      period_bilinear_form g w (n • e (period_lattice_vector l) - period_lattice_vector l') = 0 := fun w hw => by
      refine Submodule.span_le
        (p := LinearMap.ker ((period_bilinear_form g).flip (n • e (period_lattice_vector l) - period_lattice_vector l'))).2
        (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change period_bilinear_form g (period_lattice_vector k) (n • e (period_lattice_vector l) - period_lattice_vector l') = 0
      rw [map_sub, map_nsmul, period_form_eq_pairing, period_form_eq_pairing, ← h.adjoint, hw₁,
        real_pairing_period_vectors, real_pairing_period_vectors,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (period_lattice_vector l) - period_lattice_vector l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [period_form_eq_pairing, h.adjoint, fix', real_pairing, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using theta_addition_condition_of_plane_curve
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _))
    using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by
      rw [hk, mul_nsmul, hm, period_lattice_vector_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [period_lattice_vector_zero]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [period_lattice_vector_add, period_lattice_vector_add, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [period_lattice_vector_zsmul, period_lattice_vector_zsmul, map_smul, smul_comm, hk]⟩

end NumberFieldEmbeddings_1

end
