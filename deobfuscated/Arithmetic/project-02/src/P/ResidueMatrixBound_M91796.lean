import P.PresentationSupportRestriction_M14432
import P.GaloisPrimeSetEstimate_M16011
import P.ExistsAdditiveBaseChange_M00067

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open Matrix Module

theorem exists_equivariant_character (K : faltings_data) :
    ∃ χ : faltings_field_data K →* arithmetic_scheme_data, equivariant_character_condition χ := by
  have c (N : ℕ+) := HasEnoughRootsOfUnity.natCard_rootsOfUnity base_field N
  refine ⟨MonoidHom.pi fun N => (Units.coeHom _).comp ((modularCyclotomicCharacter base_field (c N)).comp
    (faltings_field_data K).subtype),
    fun s N ζ h => ?_⟩
  exact modularCyclotomicCharacter.spec base_field (c N) s.1 (rootsOfUnity.mkOfPowEq ζ h).2

theorem torsion_lattice_criterion {κ G Γ : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup G] [Monoid Γ]
    [DistribMulAction Γ G]
    {π : (κ → ℚ) →+ G} (ker : ∀ q, π q = 0 ↔ ∃ m : κ → ℤ, q = fun i => (m i : ℚ))
    (exists_theta_mem_mul_with_smul_identity : ∀ (N : ℕ+) P, (N : ℕ) • P = 0 → P ∈ π.range) : ∃ ρ : Γ →* Matrix κ κ arithmetic_scheme_data,
      ∀ (s : Γ) (N : ℕ+) (m m' : κ → ℤ), s • π (fun i => m i / N) = π (fun i => m' i / N) ↔
        (ρ s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have z (N : ℕ+) : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  let ν (N : ℕ+) : (κ → ℤ) →+ G :=
    π.comp (.mk' (fun m i => m i / N) fun a b => by ext; simp [add_div])
  have eq (N : ℕ+) (m m') : ν N m = ν N m' ↔ (fun i => (m i : ZMod N)) = fun i =>
    (m' i : ZMod N) := by
    rw [← sub_eq_zero, ← map_sub, eq_comm (b := fun i => (m' i : ZMod N))]
    simp only [funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine (ker _).trans (.trans (exists_congr fun k => funext_iff.trans (forall_congr' fun i =>
      (div_eq_iff (z N)).trans ?_)) Classical.skolem.symm)
    rw [mul_comm]
    norm_cast
  choose c hc using fun (s : Γ) (N : ℕ+) (j : κ) => show ∃ m, s • ν N (Pi.single j 1) = ν N m by
    have t : (N : ℕ) • s • ν N (Pi.single j 1) = 0 := by
      rw [smul_comm, ← map_nsmul, (eq N _ 0).2 (by ext; simp), map_zero, smul_zero]
    obtain ⟨q, e⟩ := exists_theta_mem_mul_with_smul_identity N _ t
    obtain ⟨m, k⟩ := (ker _).1 ((π.map_nsmul _ _).trans (e ▸ t))
    exact ⟨m, e.symm.trans (congrArg π (funext fun i => (eq_div_iff (z N)).2 (by
      simpa [mul_comm] using congrFun k i)))⟩
  let r (s : Γ) : Matrix κ κ arithmetic_scheme_data := of fun i j N => c s N j i
  have spec (s : Γ) (N : ℕ+) (m m' : κ → ℤ) : s • ν N m = ν N m' ↔
      (r s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
    have : s • ν N m = ν N (∑ j, m j • c s N j) := by
      conv_lhs => rw [pi_eq_sum_univ' m]
      simp only [map_sum, map_zsmul, Finset.smul_sum, smul_comm s, hc]
    rw [this, eq]
    exact iff_of_eq (congrArg (· = _) (funext fun i => by simp [r, mulVec, dotProduct, mul_comm]))
  have lift (N : ℕ+) (v : κ → ZMod N) : ∃ m : κ → ℤ, v = fun i => (m i : ZMod N) :=
    ⟨fun i => (v i).cast, by simp⟩
  have ext {a b : Matrix κ κ arithmetic_scheme_data} (h : ∀ (N : ℕ+) (m : κ → ℤ), a.map (· N) *ᵥ (fun i =>
    (m i : ZMod N)) =
      b.map (· N) *ᵥ fun i => (m i : ZMod N)) : a = b := Matrix.ext fun i j => funext fun N =>
    congrFun₂ (ext_iff_mulVec.2 fun v => (lift N v).elim fun m e => e ▸ h N m) i j
  refine ⟨⟨⟨r, ext fun N m => ?_⟩, fun s t => ext fun N m => ?_⟩, spec⟩
  · rw [(spec 1 N m m).1 (one_smul _ _), Matrix.map_one _ rfl rfl, one_mulVec]
  · obtain ⟨a, ha⟩ := lift N ((r t).map (· N) *ᵥ fun i => (m i : ZMod N))
    obtain ⟨b, hb⟩ := lift N ((r s).map (· N) *ᵥ fun i => (a i : ZMod N))
    rw [show (r s * r t).map (· N) = _ from Matrix.map_mul (f := Pi.evalRingHom _ N),
      ← mulVec_mulVec]
    exact ((spec _ N m b).1 (by rw [mul_smul, (spec t N m a).2 ha, (spec s N a b).2 hb])).trans
      (hb.symm.trans (congrArg _ ha.symm))

theorem exists_lattice_matrix_basis {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) [DiscreteTopology Λ]
    (h : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) :
      ∃ (P : Matrix (Fin g) (polynomial_map_family_condition g) ℂ) (j : _), FlatGradedFrame P j ∧
      ∀ z, z ∈ Λ ↔ ∃ m : polynomial_map_family_condition g → ℤ, z = P *ᵥ fun i => (m i : ℂ) := by
  have : DiscreteTopology Λ.toIntSubmodule := ‹_›
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨h⟩
  let b₀ := (finBasisOfFinrankEq ℤ Λ.toIntSubmodule (n := g + g) (by
    simp [ZLattice.rank ℝ, finrank_pi_fintype, mul_two])).reindex finSumFinEquiv.symm
  let b := b₀.ofZLatticeBasis ℝ
  have v (x : polynomial_map_family_condition g → ℝ) : ((of fun k i => b i k) *ᵥ fun i => (x i : ℂ)) = b.equivFun.symm x := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨of fun k i => b i k, of fun i k => b.repr (Complex.I • b k) i, ⟨Matrix.ext fun k i =>
    congrFun
    ((v _).trans (b.equivFun.symm_apply_apply _)) k, funext v ▸ b.equivFun.symm.bijective⟩, fun z =>
      ?_⟩
  refine .trans (b := z ∈ Submodule.span ℤ (Set.range b)) (by rw [Basis.ofZLatticeBasis_span]; rfl)
    ((Submodule.mem_span_range_iff_exists_fun ℤ).trans (exists_congr fun m =>
      eq_comm.trans (iff_of_eq
      (congrArg _ (funext fun k => ?_)))))
  simp [mulVec, dotProduct, mul_comm]

theorem residue_matrix_bound_1 : complex_uniformization_condition := fun K _ => by
  refine ⟨exists_equivariant_character K, fun A e => ⟨?_, fun g F N => ?_⟩⟩
  · obtain ⟨U, t, u, x⟩ := exists_additive_base_change A (e.comp (algebraMap K base_field))
    obtain ⟨d, s⟩ := topological_submodule_condition K (dedekind_domain_field_condition_2.proper_model A) U t _ u ⟨x.1, x.2, x.3, x.4⟩
    obtain ⟨P, j, p, k⟩ := @exists_lattice_matrix_basis _ u.ker d s
    have inj : Function.Injective (integral_realization_type.map_abelian_variety_points A (i := algebraMap K base_field) e rfl) :=
      map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
    let w : (polynomial_map_family_condition (faltings_bound A) → ℚ) →+ _ :=
      u.comp (P.mulVecLin.toAddMonoidHom.comp ((Rat.castHom ℂ).toAddMonoidHom.compLeft _))
    have ker (q) : w q = 0 ↔ ∃ m : _ → ℤ, q = fun i => (m i : ℚ) :=
      (k _).trans (exists_congr fun m =>
      ⟨fun o => funext fun i => by
        exact_mod_cast congrFun (p.2.1 (a₁ := fun i => q i) (a₂ := fun i => m i) o) i, fun o => by
          subst o
          exact congrArg _ (funext fun i => by simp)⟩)
    choose τ hτ using fun q => show ∃ R : faltings_model_data A, integral_realization_type.map_abelian_variety_points A e rfl R = w q by
      refine exists_point_base_change_preimage (A := dedekind_domain_field_condition_2.proper_model A)
        (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl
        (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
          (q i).den_nz) ((w.map_nsmul _ _).symm.trans
          ((ker _).2 ⟨fun i => (∏ l ∈ Finset.univ.erase i, (q l).den : ℕ) * (q i).num,
            funext fun i => ?_⟩))
      rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), nsmul_eq_mul,
        Nat.cast_mul, mul_assoc,
        Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
    let π : (polynomial_map_family_condition (faltings_bound A) → ℚ) →+ faltings_model_data A :=
      .mk' τ fun a b => inj (by simp only [map_add, hτ])
    obtain ⟨ρ, hρ⟩ := torsion_lattice_criterion (Γ := faltings_field_data K) (π := π) (fun q => by
      rw [← ker, ← hτ, map_eq_zero_iff _ inj]
      rfl) fun N R o => by
        obtain ⟨z, hz⟩ := x.surj (integral_realization_type.map_abelian_variety_points A e rfl R)
        obtain ⟨m, q⟩ :=
          (k ((N : ℕ) • z)).1 (by
            rw [AddMonoidHom.mem_ker, map_nsmul, hz, ← map_nsmul, o, map_zero])
        refine ⟨fun i => m i / N,
          inj ((hτ _).trans (.trans (congrArg u (nsmul_right_injective N.ne_zero ?_)) hz))⟩
        beta_reduce
        rw [q, ← map_nsmul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])
    exact ⟨⟨U, t, u, P, j, π, ρ, rfl, x, p, k, hτ, hρ⟩⟩
  · have inj : Function.Injective (integral_realization_type.map_abelian_variety_points A (i := algebraMap K base_field) e rfl) :=
      map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
    refine (exists_finite_fixing_set
      (finite_nsmul_kernel arithmetic_geometry_principle_1
      (dedekind_domain_field_condition_2.proper_model A) N.ne_zero)).imp fun Z h s f =>
      ext_iff_mulVec.2 fun v => ?_
    have := (F.exponent_comparison s N (fun i => (v i).cast) _).1
      (h s f _ (show (N : ℕ) • F.torsion _ = 0 from inj (by
      rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
      exact ⟨fun i => (v i).cast, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀, -ZMod.intCast_cast])⟩)))
    simpa using this

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : padic_galois_group} {e : rational_alg_closure →+* ℂ}

private theorem equivariant_period_evaluation {A : Type} [AddCommGroup A] {j : period_coordinate_space (Fin g) →+ A}
    {σ : RingAut ℂ}
    {φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ A} (h : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ)
      (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))),
      H.PosSemidef ∧
      (∀ a b, B a b = (period_pairing_1 H (period_vector Ω a) (period_vector Ω b)).im) ∧
        TorsionPhasePermutation.series_approximation_condition j B ∧ TorsionPhasePermutation.period_form_galois_condition j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : is_full_lattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := exists_period_lattice_vector (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (period_lattice_vector l) = 0 ↔ ‖P.symm (P (period_lattice_vector l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (genus_differential_data g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (genus_differential_data g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (genus_differential_mem_period_lattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g)) :=
    ((φ ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have exi_136 {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : TorsionPhasePermutation.ConjugatePeriodLattices Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (TorsionPhasePermutation.exists_period_relation_both_sides h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (TorsionPhasePermutation.exists_period_relation_both_sides h hσ a).1.elim fun a' k => ⟨P a', exi_136.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [exi_136, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [exi_136, map_zero, map_zero,
      map_eq_zero_iff _ (TorsionPhasePermutation.specialization_injective _)]; rfl,
    fun x => (h.integral_of_derivation_valuation_bounds ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, -, definable_formula_exists_arrays, eva_104⟩ := cg.exists_theta_with_periods
  let A : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (period_pairing_1 H (P a) (P b)).im)
    (fun _ _ _ => by simp [period_pairing_1, mulVec_add]) (fun _ _ _ => by
      simp [period_pairing_1, mulVec_smul])
    (fun _ _ _ => by simp [period_pairing_1]) fun _ _ _ => by simp [period_pairing_1]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := definable_formula_exists_arrays 0 0 G.zero_mem
    exact (theta_projective_addition_law h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : TorsionPhasePermutation.series_approximation_condition j A :=
    fun a ha b hb => (HermitianThetaLaw.theta_period_form_properties aeval_mem_span_of_quotient_span lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (HermitianThetaLaw.theta_period_form_properties aeval_mem_span_of_quotient_span lt t0).1, fun a b => hP ▸ rfl, int,
    TorsionPhasePermutation.torsion_phase_compatibility hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := eva_104 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨TorsionPhasePermutation.mem_fixer_image_of_forall hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def period_galois_compatibility {A : ProperIntegralVariety K} (j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 A e)
    (γ : number_field_extension_data_1 K) (σ : RingAut ℂ)
    (B : period_coordinate_space (Fin g) → period_coordinate_space (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : weierstrass_representation_space A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 →
    variety_base_change.map_abelian_variety_points A e rfl P = j a →
    variety_base_change.map_abelian_variety_points A e rfl Q = j b → variety_base_change.map_abelian_variety_points A e rfl (γ • P) = j a' →
      variety_base_change.map_abelian_variety_points A e rfl (γ • Q) = j b' →
      σ (complex_phase (16 * real_pairing a b) ^ (2 * n)) = complex_phase (B a' b') ^ (2 * n)

open CategoryTheory in
theorem exists_complex_matrix_and_bilinear_form [NumberField K] {A : ProperIntegralVariety K}
    {j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 A e} (t : dedekind_domain_field_condition_2.VarietyPeriodMap A Ω j)
    (γ : number_field_extension_data_1 K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))),
        H.PosSemidef ∧
        (∀ a b, B a b = (period_pairing_1 H (period_vector Ω a) (period_vector Ω b)).im) ∧
          TorsionPhasePermutation.series_approximation_condition j B ∧ period_galois_compatibility j γ σ fun a b => B a b) ∧
      ((∀ P : weierstrass_representation_space A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        period_galois_compatibility j γ σ fun a b => 16 * real_pairing a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := variety_base_change.map_abelian_variety_points A (i := algebraMap K rational_alg_closure) e rfl
  have inj : Function.Injective io := map_abelian_variety_points_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : dedekind_domain_field_condition_2.complex_realization_1 A e} (q : n • y = 0) : ∃ P, io P = y :=
    exists_point_base_change_preimage
      (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl z q
  have fx (σ : fixing_subgroup_1 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ (dedekind_domain_field_condition_2.complex_realization_1 A e) :=
    { toFun σ := (dedekind_domain_field_condition_2.complex_realization_endomorphism A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 (RingHom.id ℂ) ≫ P.point_morphism = _
        simp [spec_map_2])
      map_mul' σ τ := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.point_morphism =
          spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 (τ.1 : ℂ →+* ℂ) ≫ P.point_morphism
        simp [spec_map_2]) }
  have admissible_polynomial_family_estimate (σ : fixing_subgroup_1 (e '' K)) (ν : number_field_extension_data_1 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := variety_base_change.ext (by
    change spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 e ≫ _ =
      spec_map_2 e ≫ spec_map_2 (ν.1 : rational_alg_closure →+* rational_alg_closure) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_1, spec_map_comp_1]
    congr 2
    exact RingHom.ext q)
  have ga : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_point_stabilizer_support P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_induced_field_map e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.torsion_phase_of_fixed_embedding (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_1 e γ.1
  have exists_valuation_comparison_family : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : TorsionPhasePermutation.period_form_galois_condition j φ B σ) : period_galois_compatibility j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨TorsionPhasePermutation.mem_fixer_image_of_forall exists_valuation_comparison_family, by
        rw [← ha, ← ha']; exact admissible_polynomial_family_estimate _ γ hσ P⟩ ⟨TorsionPhasePermutation.mem_fixer_image_of_forall exists_valuation_comparison_family, by
          rw [← hb, ← hb']; exact admissible_polynomial_family_estimate _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := equivariant_period_evaluation ga exists_valuation_comparison_family
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i =>
    key (dedekind_domain_field_condition_2.period_action_of_fixing_torsion_1 ga ⟨σ,
      TorsionPhasePermutation.mem_fixer_image_of_forall exists_valuation_comparison_family⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, admissible_polynomial_family_estimate _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix
open scoped ComplexOrder

variable {K : padic_galois_group} {A : AbelianVariety_2 K} {e : rational_alg_closure →+* ℂ} {g : ℕ}
    {F : Com_100 A e g} {χ : faltings_field_data K →* arithmetic_scheme_data}
  {s : faltings_field_data K} {σ : RingAut ℂ} {E D : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ}

private theorem equivariant_character_condition.root_of_unity_action (h : equivariant_character_condition χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) (N : ℕ+)
    {w : ℂ}
    (hw : w ^ (N : ℕ) = 1) : σ w = w ^ (χ s N).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot rational_alg_closure N
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective e.injective).eq_pow_of_pow_eq_one hw
  rw [map_pow, hσ, h s N ζ hζ.pow_eq_one, map_pow, pow_right_comm]

theorem period_pairing_compatibility (h : equivariant_character_condition χ) (hσ : ∀ z,
    σ (e z) = e (s.1 z)) {j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 (dedekind_domain_field_condition_2.proper_model A) e}
    {T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] period_coordinate_space (Fin g)} (hj : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i =>
      (x i : ℂ)))
    (hE : ∀ x y, real_pairing (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) {B} (hD : ∀ x y,
      B (T x) (T y) = x ⬝ᵥ D.map (↑) *ᵥ y)
    (pair : period_galois_compatibility (A := dedekind_domain_field_condition_2.proper_model A) j ⟨s.1, s.2⟩ σ B) (N : ℕ+) :
      ∃ R : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ,
      R.map (↑) = (F.law s).map (· (16 * N)) ∧ R.map (↑) = (F.law s).map (· N) ∧
        ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((χ s N).val * E i k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, n = 16 * N := ⟨_, rfl⟩
  have cast : (n : ℕ) = 16 * N := by rw [hn]; rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  obtain ⟨R, hR⟩ : ∃ R : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, R.map (↑) = (F.law s).map (· n) :=
    ⟨of fun i k => (F.law s i k n).val, by ext; simp⟩
  have col (M : ℕ+) :
    R.map (↑) = (F.law s).map (· M) ↔ ∀ k, s • F.torsion (fun i => (1 : Matrix _ _ ℤ) i k / M) =
      F.torsion fun i => R i k / M := by
    simp only [F.exponent_comparison, ← ext_iff, funext_iff]
    exact forall_comm.trans (forall₂_congr fun k i => by
      simp [mulVec, dotProduct, one_apply, eq_comm])
  have law := (col n).1 hR
  have pt (m : polynomial_map_family_condition g → ℤ) :
    variety_base_change.map_abelian_variety_points (dedekind_domain_field_condition_2.proper_model A) e rfl (F.torsion fun i => m i / n) =
      j (T ((n : ℝ)⁻¹ • fun i => (m i : ℝ))) :=
    (F.map_torsion _).trans ((hj _).trans (congrArg (fun v =>
      F.exp (F.period *ᵥ v)) (funext fun i => by
      simp [div_eq_inv_mul]))).symm
  have kill (m : polynomial_map_family_condition g → ℤ) : (n : ℕ) • F.torsion (fun i => m i / n) = 0 :=
    map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
      (((congrArg _ (map_nsmul F.torsion _ _).symm).trans
      ((F.map_torsion _).trans ((F.kernel _).2 ⟨m, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀])⟩))).trans (map_zero _).symm)
  refine ⟨R, hn ▸ hR, (col N).2 fun k => ?_, fun i k => ?_⟩
  · have up (m : polynomial_map_family_condition g → ℤ) : (fun i => (m i / N : ℚ)) = 16 • fun i => (m i / n : ℚ) :=
      funext fun i => by
      simp only [cast, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      field_simp
    rw [up fun i => R i k, up fun i => (1 : Matrix _ _ ℤ) i k, map_nsmul, map_nsmul, smul_comm, law]
  have root := Complex.isPrimitiveRoot_exp n n.ne_zero
  have value (c z : ℤ) : complex_phase (c * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * z) : ℝ)) ^ (2 * n : ℕ) =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ c) ^ z := by
    rw [complex_phase, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, cast]
    congr 1
    push_cast
    field_simp
  have := pair n _ _ _ _ _ _ n.ne_zero (kill _) (kill _) (pt _) (pt _) ((congrArg _ (law i)).trans
    (pt _))
    ((congrArg _ (law k)).trans (pt _))
  have entry (X Y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
    (fun a => (X a i : ℝ)) ⬝ᵥ Y.map (↑) *ᵥ (fun a => (X a k : ℝ)) =
      (Xᵀ * Y * X) i k := by
    rw [Matrix.mul_assoc]
    simp only [mul_apply, dotProduct, mulVec, map_apply, transpose_apply, Int.cast_sum,
      Int.cast_mul]
  simp only [hE, hD, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, entry,
    transpose_one, Matrix.one_mul,
    Matrix.mul_one] at this
  replace this :=
    ((congrArg σ (value 16 _)).symm.trans this).trans ((congrArg (complex_phase · ^ _) (by simp)).trans
    (value 1 ((Rᵀ * D * R) i k)))
  generalize Complex.exp _ = ζ at root this
  rw [map_zpow₀, h.root_of_unity_action hσ N (by rw [← root.pow_eq_one, cast, pow_mul]; rfl), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← _root_.zpow_mul, zpow_one] at this
  have := (root.zpow_eq_one_iff_dvd _).1 ((zpow_sub₀ (root.ne_zero n.ne_zero) _ _).trans
    ((div_eq_one_iff_eq (zpow_ne_zero _ (root.ne_zero n.ne_zero))).2 this.symm))
  rwa [cast] at this

theorem integral_matrix_pair_of_congruence (h : ∀ N : ℕ+, ∃ R : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ,
    R.map (↑) = (F.law s).map (· N) ∧ ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * (16 • D) * R) i k - 16 *
      ((χ s N).val * E i k)) :
    integral_matrix_pair_condition (F.law s) (χ s) E D := by
  ext i k N
  obtain ⟨R, hR, h⟩ := h N
  have := h i k
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sub,
    mul_dvd_mul_iff_left (by norm_num), ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  replace hR (a b) : F.law s a b N = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using this.symm

theorem arithmetic_scheme_condition_holds_3 : arithmetic_scheme_condition_4 := fun K _ A e g F χ hχ E k hE => by
  obtain ⟨Ω, N, C, h_mem_2487, hN, hP, hC⟩ := exists_nonsingular_period_approximation F.flat_graded_frame hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_loc_21107 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_mem_2487.exists_period_linear_equiv
  let T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] period_coordinate_space (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ period_vector Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, period_vector]
    congr 3 <;> exact funext fun i => by simp [T, complexify_vector_1, mulVec, dotProduct]
  have h_loc_3002 (m : polynomial_map_family_condition g → ℤ) :
    T (fun i => m i) = period_lattice_vector ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, period_lattice_vector, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 (dedekind_domain_field_condition_2.proper_model A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ period_vector Ω a) := by rw [← hper]; rfl
  have h_loc_10535 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : polynomial_map_family_condition g → ℤ) : j (T fun i => m i) = 0 := (h_loc_10535 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : dedekind_domain_field_condition_2.VarietyPeriodMap (dedekind_domain_field_condition_2.proper_model A) Ω j := ⟨F.dim_eq, h_mem_2487, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_period_lattice_iff_exists_vector.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_loc_3002 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_loc_21107, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_period_lattice_iff_exists_vector.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_loc_3002, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show period_lattice_vector _ = C.det • period_lattice_vector l by
        ext <;> simp [period_lattice_vector], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, hN, hj⟩
  have hsym (x y) : real_pairing (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, real_pairing, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have scale (X : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) : (16 • X).map ((↑) : ℤ → ℝ) = (16 : ℝ) • X.map (↑) :=
    ext fun a b => Int.cast_mul 16 (X a b)
  refine ⟨fun s => ?_, fun s h₁ h₂ => ?_⟩
  · obtain ⟨σ, hσ, ⟨H, B, map_aeval_eq_aeval_map_of_compatible, hB, int, pair⟩, -⟩ := exists_complex_matrix_and_bilinear_form t ⟨s.1, s.2⟩
    choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
    replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
      rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
        toBilin'_toMatrix']
      · rfl
      ext a b
      have u (a : polynomial_map_family_condition g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
        funext fun i => by simp [Pi.single_apply]
      simp [← hD, u]
    have lift := period_pairing_compatibility hχ hσ h_loc_10535 hsym hD pair
    obtain ⟨E', hle_121⟩ : ∃ E', of D = 16 • E' := by
      obtain ⟨R, hR, -, h⟩ := lift 1
      have unit : IsUnit (R.map ((↑) : ℤ → ZMod 16)) :=
        (show _ = _ from hR) ▸ ((Group.isUnit s).map F.law).map
          (Pi.evalRingHom _ (16 * 1)).mapMatrix
      have : (R.map (↑))ᵀ * (of D).map ((↑) : ℤ → ZMod 16) * R.map (↑) = 0 := by
        ext a b
        simpa [mul_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2
          ((dvd_sub_left (dvd_mul_right _ _)).1 (h a b))
      rw [unit.mul_left_eq_zero, ((isUnit_transpose _).2 unit).mul_right_eq_zero] at this
      choose E' hle_121 using fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 (congrFun₂ this a b)
      exact ⟨of E', ext fun a b => (hle_121 a b).trans (nsmul_eq_mul _ _).symm⟩
    rw [hle_121] at lift hD
    have conj := integral_matrix_pair_of_congruence (s := s) fun N => (lift N).imp fun _ h => h.2
    replace hD (x y) :
      16 * (x ⬝ᵥ E'.map (↑) *ᵥ y) = (period_pairing_1 H (period_vector Ω (T x))
      (period_vector Ω (T y))).im := by
      rw [← hB, hD, scale, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have re (x y) :
      16 * (x ⬝ᵥ (F.complexᵀ * E'.map (↑)) *ᵥ y) = (period_pairing_1 H (period_vector Ω (T x))
      (period_vector Ω (T y))).re := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hD,
        show period_vector Ω (T (F.complex *ᵥ x)) =
        Complex.I • period_vector Ω (T x) from inj (by
          rw [mulVec_smul, hT, hT, ← smul_mulVec, ← F.flat_graded_frame.1, ← mulVec_mulVec]
          exact congrArg _ (funext fun i => by simp [mulVec, dotProduct]))]
      simp [period_pairing_1, mulVec_smul]
    have single (X : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ) (a b) :
      X a b = Pi.single a 1 ⬝ᵥ X *ᵥ Pi.single b 1 := by simp
    refine ⟨E', ext fun a b => Int.cast_injective (α := ℝ) (mul_left_cancel₀ (by
      norm_num : (16 : ℝ) ≠ 0) ?_),
      (PosSemidef.of_dotProduct_mulVec_nonneg (ext fun a b => mul_left_cancel₀ (by
        norm_num : (16 : ℝ) ≠ 0) ?_)
        fun x => nonneg_of_mul_nonneg_right
          ((Complex.nonneg_iff.1 (map_aeval_eq_aeval_map_of_compatible.dotProduct_mulVec_nonneg _)).1.trans_eq
          (re x x).symm) (by norm_num)).posDef_iff_det_ne_zero.2 ?_, conj⟩
    · have := (congrArg (16 * ·) (single (E'.map (↑)) b a)).trans (hD _ _)
      rw [period_pairing_conj_symm map_aeval_eq_aeval_map_of_compatible.1, Complex.conj_im, ← hD, ← single] at this
      simpa using this
    · rw [conjTranspose_apply, star_trivial, single (_ * _) a b, single (_ * _) b a, re, re,
        period_pairing_conj_symm map_aeval_eq_aeval_map_of_compatible.1, Complex.conj_re]
    rw [det_mul, cast]
    refine mul_ne_zero det.1 (Int.cast_ne_zero.2 fun z => det.2 (zero_dvd_iff.1 (arithmetic_scheme_data.galois_prime_set_estimate ?_)))
    have := congrArg Matrix.det conj
    rw [det_mul, det_mul, det_smul, cast, cast, z, Int.cast_zero, mul_zero, zero_mul, eq_comm,
      (((Group.isUnit s).map χ).pow _).mul_right_eq_zero] at this
    simp [this]
  obtain ⟨σ, hσ, -, pair⟩ := exists_complex_matrix_and_bilinear_form t ⟨s.1, s.2⟩
  refine integral_matrix_pair_of_congruence fun N => (period_pairing_compatibility hχ hσ h_loc_10535 hsym (fun x y => ?_)
    (pair (fun Q hQ => ?_) ?_) N).imp fun _ h => h.2
  · rw [hsym, scale, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  · obtain ⟨z, hz⟩ := F.exp_parameter_spec.surj (variety_base_change.map_abelian_variety_points (dedekind_domain_field_condition_2.proper_model A) e rfl Q)
    obtain ⟨m, hm⟩ := (F.kernel (16 • z)).1 ((map_nsmul _ _ _).trans ((congrArg _ hz).trans
      (((map_nsmul (variety_base_change.map_abelian_variety_points (dedekind_domain_field_condition_2.proper_model A) e rfl) 16 Q).symm.trans (by
        rw [show 16 = 2 * 8 from rfl, mul_smul, hQ, smul_zero, map_zero]
        rfl)))))
    obtain rfl : F.torsion (fun i => m i / (16 : ℕ+)) = Q :=
      map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
      ((F.map_torsion _).trans ((congrArg _ (nsmul_right_injective (show 16 ≠ 0 by norm_num) (by
        beta_reduce
        rw [hm, ← mulVec_smul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])))).trans hz))
    exact (F.exponent_comparison s 16 m m).2 (by rw [h₁, one_mulVec])
  · rw [hχ.root_of_unity_action (s := s) hσ 16 (by
      rw [show ((16 : ℕ+) : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]), h₂]
    exact pow_one _

end NumberFieldEmbeddings_1

end
