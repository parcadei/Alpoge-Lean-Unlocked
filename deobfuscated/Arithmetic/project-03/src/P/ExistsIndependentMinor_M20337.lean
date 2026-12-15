module
public import P.LocalizationRelationOfWeightedSumEqZer_M25304
public import P.ExistsChartResidueHom_M30500
public import P.ExistsMultiplierMemLocalCutoff_M92152
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem sum_smul_differential_eq_zero {y : ι → K} {P : GeneratingPointData B ν g y} {c : ι} (hP : P.is_admissible_coordinate c) {α : Type}
    (s : Finset α) (u v : α → exists_chart_for_parameter_fiber B y c) (h : ∀ j, ∑ a ∈ s, (u a : K) * P.deriv j (v a) = 0) :
    ∑ a ∈ s, u a • KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c) (v a) = 0 := by
  let e := s.equivFin
  have key := hP s.card (fun k => u (e.symm k)) (fun k => v (e.symm k)) fun j =>
    (e.symm.sum_comp fun a : s => (u a : K) * P.deriv j (v a)).trans
      ((Finset.sum_coe_sort s fun a => (u a : K) * P.deriv j (v a)).trans (h j))
  rw [← Finset.sum_coe_sort s, ← key]
  exact (e.symm.sum_comp fun a : s => u a • KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c) (v a)).symm

theorem smul_differential_mem_ideal_smul {y : ι → K} {c : ι} (I : Ideal B) {t : exists_chart_for_parameter_fiber B y c}
    (ht : t ∈ I.map (algebraMap B (exists_chart_for_parameter_fiber B y c))) (ω : Ω[exists_chart_for_parameter_fiber B y c⁄B]) :
    t • ω ∈ I • (⊤ : Submodule B Ω[exists_chart_for_parameter_fiber B y c⁄B]) := by
  induction ht using Submodule.span_induction generalizing ω with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [algebraMap_smul]
    exact Submodule.smul_mem_smul hb trivial
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_smul]
    exact add_mem (hx ω) (hz ω)
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hx _

theorem differential_mem_ideal_smul {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : GeneratingPointData B ν g y) {c : ι}
    (hP : P.is_admissible_coordinate c) (I : Ideal B) (f : exists_chart_for_parameter_fiber B y c)
    (h : ∀ E i, P.field E i f ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule) :
    KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c) f ∈ I • (⊤ : Submodule B Ω[exists_chart_for_parameter_fiber B y c⁄B]) := by
  classical
  let d : Derivation B (exists_chart_for_parameter_fiber B y c) (Fin g → K) :=
    { toFun := fun t j => P.deriv j t
      map_add' := fun a b => by ext j; simp
      map_smul' := fun r a => by ext j; simp
      map_one_eq_zero' := by ext j; simp
      leibniz' := fun a b => by ext j; simp [Subalgebra.smul_def] }
  let Φ := d.liftKaehlerDifferential
  have hΦ : ∀ t, Φ (KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c) t) = fun j => P.deriv j t :=
    fun t => d.liftKaehlerDifferential_comp_D t
  have hinj : ∀ ω, Φ ω = 0 → ω = 0 := by
    intro ω hω
    have hmem : ω ∈ Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range (KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    obtain ⟨u, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine sum_smul_differential_eq_zero hP u.support (fun t => u t) id fun j => ?_
    have := congrFun hω j
    simpa [Finsupp.sum, map_sum, hΦ, Subalgebra.smul_def] using this
  have hcov : ∀ e, ∃ ω, Φ ω = P.index_eq e := by
    intro e
    have hle : Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range fun a j => P.deriv j (y a / y c)) ≤
        LinearMap.range Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hΦ ⟨_, div_coordinate_mem_chart_1 y a c⟩⟩
    exact hle (P.index_mem_span_ratio_derivatives hy c e)
  choose ω hω using hcov
  have h1 : (1 : B) ∈ Ideal.span (Set.range P.minor) := P.ideal_matrix_eq ▸ Submodule.mem_top
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  let exists_bounded_conjugate_fields : (Fin g → ν) → Fin g → exists_chart_for_parameter_fiber B y c := fun E i => ⟨P.field E i f, P.field_mem_chart hy E i f.2⟩
  have h_loc_10146 : ∑ E ∈ b.support, b E • ∑ i, exists_bounded_conjugate_fields E i • ω (E i) ∈ I • (⊤ : Submodule B Ω[exists_chart_for_parameter_fiber B y c⁄B]) :=
    Submodule.sum_mem _ fun E _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      smul_differential_mem_ideal_smul I ((mem_smul_submodule_iff_mem_map _ I _).mp (h E i)) _)
  suffices e : KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c) f = ∑ E ∈ b.support, b E • ∑ i, exists_bounded_conjugate_fields E i • ω (E i) by
    rw [e]
    exact h_loc_10146
  rw [← sub_eq_zero]
  apply hinj
  rw [map_sub, sub_eq_zero, hΦ]
  ext j
  have height_bihomogeneous_le : ∀ E, ∑ i, P.field E i f * P.index_eq (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
    intro E
    have := congrFun (P.matrix_relation_of_mem_span E fun j => P.deriv j f) j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [GeneratingPointData.field]
  have hb' := congrArg (fun z => algebraMap B K z * P.deriv j f) hb
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, smul_eq_mul, map_mul, map_one, one_mul] at hb'
  simp only [map_sum, LinearMap.map_smul_of_tower, hω, Finset.sum_apply, Pi.smul_apply,
    Subalgebra.smul_def, smul_eq_mul, exists_bounded_conjugate_fields, height_bihomogeneous_le]
  refine hb'.symm.trans (Finset.sum_congr rfl fun E _ => ?_)
  rw [Algebra.smul_def]
  ring

theorem exi_129 {S κ L : Type} [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S)
    (wed_100 : LinearIndependent S v) : ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0 := by
  have : Fintype L := Fintype.ofFinite L
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := wed_100
  have hlo_136 : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι', a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι' := Finite.of_injective a ha
  have : Fintype ι' := Fintype.ofFinite ι'
  let b : Module.Basis ι' S (κ → S) := Module.Basis.mk hli (by rw [commuting_matrix_polynomial_relation, hlo_136])
  let e : κ ≃ ι' := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

theorem rank_bound_of_residue_field_minors {B' : Type} [CommRing B'] [Algebra B B']
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) B'] {J L : Type} [Finite J] [Finite L]
    (v : J → L → B) (r : ℕ)
    (h : ∀ (𝔪 : Ideal B') [𝔪.IsMaximal], ∃ β : Fin r → J,
      LinearIndependent (B' ⧸ 𝔪) fun b l => Ideal.Quotient.mk 𝔪 (algebraMap B B' (v (β b) l))) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b l => x (v (β b) l) := by
  classical
  set S := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  let minor : (Fin r → J) × (Fin r → L) → B := fun p => (Matrix.of fun b c => v (p.1 b) (p.2 c)).det
  set I := Ideal.span (Set.range minor)
  have htop : I.map (algebraMap B B') = ⊤ := by
    by_contra eva_108
    obtain ⟨𝔪, h_ne_224, hle⟩ := Ideal.exists_le_maximal _ eva_108
    obtain ⟨β, hβ⟩ := h 𝔪
    let := Ideal.Quotient.field 𝔪
    obtain ⟨γ, hγ⟩ := exi_129 (S := B' ⧸ 𝔪) _ hβ
    apply hγ
    let φ := (Ideal.Quotient.mk 𝔪).comp (algebraMap B B')
    have hmem : φ (minor (β, γ)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)))
    rw [← hmem, RingHom.map_det, ← Matrix.det_transpose]
    congr 1
  have h1 : (1 : B') ∈ I.map (algebraMap B B') := htop ▸ Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff S B').mp h1
  rw [one_mul] at hx
  obtain ⟨⟨t, ht⟩, hct⟩ := (IsLocalization.eq_iff_exists S B').mp hx
  obtain ⟨z, hz, h_arg_8381⟩ := Submonoid.mem_map.mp (mul_mem ht hs)
  have h_loc_8439 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  refine ⟨z.natAbs, Int.natAbs_pos.mpr h_loc_8439, fun A _ x hN => ?_⟩
  have hxz : x (t * s) ≠ 0 := by
    rw [← h_arg_8381, algebraMap_int_eq, eq_intCast, map_intCast]
    intro h0
    apply hN
    have h2 : ((z.natAbs : ℤ) : A) ^ 2 = (z : A) ^ 2 := by rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [h0, zero_pow two_ne_zero, Int.cast_natCast] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have h_loc_17787 : t * s ∈ I := by
    rw [hct]
    exact I.mul_mem_left t ha
  by_contra hcon
  have szp_100 : ∀ p, x (minor p) = 0 := by
    intro p
    by_contra hp
    let M : Matrix (Fin r) (Fin r) A := Matrix.of fun b c => x (v (p.1 b) (p.2 c))
    have hM : M.det ≠ 0 := by
      rwa [show M = x.mapMatrix (Matrix.of fun b c => v (p.1 b) (p.2 c)) from rfl, ← RingHom.map_det]
    have hrows : LinearIndependent A fun b => M b :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM))
    exact hcon ⟨p.1, LinearIndependent.of_comp (LinearMap.funLeft A A p.2) hrows⟩
  have hbot : Ideal.map x I = ⊥ := by
    rw [Ideal.map_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact szp_100 p
  have hxI := Ideal.mem_map_of_mem x h_loc_17787
  rw [hbot, Ideal.mem_bot] at hxI
  exact hxz hxI

theorem cutoff_le_span_relation_terms (y : ι → K) (m : ℕ) :
    local_sq_error_cutoff_estimate B y m ≤ Submodule.span B (Set.range fun β : Fin m → ι => relation_term_combination y β) := by
  induction m with
  | zero =>
    rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_eq_span, Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.subset_span ⟨Fin.elim0, by simp [relation_term_combination]⟩
  | succ m ih =>
    rw [local_sq_error_cutoff_estimate, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [relation_term_combination, Fin.prod_univ_castSucc]⟩

theorem residue_tensor_eq_zero_of_mem_smul {B' : Type} [CommRing B'] [Algebra B' K] {y : ι → K} {m : ℕ} (𝔪 : Ideal B')
    [𝔪.IsPrime] (x : local_sq_error_cutoff_estimate B' y m) (hx : (x : K) ∈ 𝔪 • local_sq_error_cutoff_estimate B' y m) :
    (1 : 𝔪.ResidueField) ⊗ₜ[B'] x = 0 := by
  obtain ⟨x, hxm⟩ := x
  change x ∈ 𝔪 • local_sq_error_cutoff_estimate B' y m at hx
  revert hxm
  refine Submodule.smul_induction_on' hx
    (p := fun x _ => ∀ h : x ∈ local_sq_error_cutoff_estimate B' y m, (1 : 𝔪.ResidueField) ⊗ₜ[B'] (⟨x, h⟩ : local_sq_error_cutoff_estimate B' y m) = 0) ?_ ?_
  · intro r hr p hp h
    have e : (⟨r • p, h⟩ : local_sq_error_cutoff_estimate B' y m) = r • ⟨p, hp⟩ := rfl
    rw [e, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).mpr hr, zero_tmul]
  · intro x hx z hz ihx ihz h
    have e : (⟨x + z, h⟩ : local_sq_error_cutoff_estimate B' y m) = ⟨x, Submodule.smul_le_right hx⟩ + ⟨z, Submodule.smul_le_right hz⟩ := rfl
    rw [e, tmul_add, ihx, ihz, add_zero]

theorem linear_independent_quotient_of_residue {B' J L : Type} [CommRing B'] (𝔪 : Ideal B') [𝔪.IsMaximal]
    (w : J → L → B') (h : LinearIndependent 𝔪.ResidueField fun b l => algebraMap B' 𝔪.ResidueField (w b l)) :
    LinearIndependent (B' ⧸ 𝔪) fun b l => Ideal.Quotient.mk 𝔪 (w b l) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let φ : B' ⧸ 𝔪 →+* 𝔪.ResidueField :=
    Ideal.Quotient.lift 𝔪 (algebraMap B' 𝔪.ResidueField) fun a ha =>
      (Ideal.algebraMap_residueField_eq_zero).mpr ha
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  refine φ.injective ?_
  rw [map_zero]
  refine h s (fun b => φ (c b)) ?_ i hi
  ext l
  have := congrArg φ (congrFun hc l)
  simpa [Finset.sum_apply, map_sum, φ] using this

theorem localized_module_rank_bound {B' : Type} [CommRing B'] [Algebra ℚ B'] [IsNoetherianRing B']
    [Algebra B B'] [Algebra B' K] [IsScalarTower B B' K] [FaithfulSMul B' K]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) B'] [Finite ι] [Finite ν]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : GeneratingPointData B ν g y) (P' : GeneratingPointData B' ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.index_eq = P.index_eq) (wed_100 : P'.volume = P.volume)
    (c₀ : ι) (hf : P'.is_admissible_coordinate c₀) (eval2_smul_of_is_homogeneous : ∀ c, Algebra.Smooth B' (exists_chart_for_parameter_fiber B' y c)) {n r : ℕ}
    (hs : ∀ I, vanishing_to_order B' y I n) (hi : ∀ I, local_ideal_condition_2 B' y I n)
    (h_loc_2874 : ∀ (𝔪 : Ideal B') [𝔪.IsMaximal], ∃ s : Algebra.adjoin B' (Set.range y) →ₐ[B'] B',
      s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hp : Module.Projective B (local_sq_error_cutoff_estimate B y n)) (hr : Module.finrank B (local_sq_error_cutoff_estimate B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → local_sq_error_cutoff_estimate B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → local_sq_error_cutoff_estimate B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y (β b))⟩) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set S := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  have h_inj_110 : Function.Injective (algebraMap B K) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra analytic_polynomial_condition_of_special_linear
    have : Nontrivial B := nontrivial_of_ne b 0 analytic_polynomial_condition_of_special_linear
    have hrank : Module.rank B (local_sq_error_cutoff_estimate B y n) = 0 :=
      rank_eq_zero_iff.mpr fun x => ⟨b, analytic_polynomial_condition_of_special_linear, Subtype.ext (by simp [Algebra.smul_def, hb])⟩
    have h0 : Module.finrank B (local_sq_error_cutoff_estimate B y n) = 0 := by simp [Module.finrank, hrank]
    omega
  have h_inj_92 : Function.Injective (algebraMap B' K) := FaithfulSMul.algebraMap_injective B' K
  have : IsDomain B' := h_inj_92.isDomain (algebraMap B' K)
  have h_inj_160 : Function.Injective (algebraMap B B') := by
    intro a b hab
    apply h_inj_110
    rw [IsScalarTower.algebraMap_apply B B' K, hab, ← IsScalarTower.algebraMap_apply]
  have : FaithfulSMul B B' := (faithfulSMul_iff_algebraMap_injective B B').mpr h_inj_160
  let h_loc_182 : local_sq_error_cutoff_estimate B y n →ₗ[B] local_sq_error_cutoff_estimate B' y n :=
    { toFun := fun x => ⟨x, mem_local_estimate_of_extension y n x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hloc : IsLocalizedModule S h_loc_182 := by
    refine ⟨fun s => ?_, fun g' => ?_, fun {x₁ x₂} e => ⟨1, ?_⟩⟩
    · obtain ⟨u, hu⟩ := IsLocalization.map_units B' s
      have e : ⇑(algebraMap B (Module.End B (local_sq_error_cutoff_estimate B' y n)) s) = fun a => u • a := by
        ext a
        rw [Module.algebraMap_end_apply, Units.smul_def, hu, algebraMap_smul]
      rw [Module.End.isUnit_iff, e]
      exact MulAction.bijective u
    · obtain ⟨s, hs, hsg⟩ := exists_multiplier_mem_local_cutoff S y n g'.2
      exact ⟨(⟨_, hsg⟩, ⟨s, hs⟩), rfl⟩
    · rw [one_smul, one_smul]
      exact Subtype.ext (congrArg (fun z : local_sq_error_cutoff_estimate B' y n => (z : K)) e)
  have hbc : IsBaseChange B' h_loc_182 := IsLocalizedModule.isBaseChange S B' h_loc_182
  have h_loc_13710 : Module.finrank B' (local_sq_error_cutoff_estimate B' y n) = r + 1 := by rw [hbc.finrank_eq, hr]
  have : Module.Flat B' (local_sq_error_cutoff_estimate B' y n) := Module.Flat.isBaseChange B B' (local_sq_error_cutoff_estimate B y n) _ hbc
  have : Module.Finite B' (local_sq_error_cutoff_estimate B' y n) := Module.Finite.iff_fg.mpr (fg_local_cutoff_ideal y n)
  have h_loc_6873 : Submodule.span B' (Set.range fun β : Fin n → ι =>
      (⟨relation_term_combination y β, monomial_mem_span_1 B' y β⟩ : local_sq_error_cutoff_estimate B' y n)) = ⊤ := by
    apply Submodule.map_injective_of_injective (local_sq_error_cutoff_estimate B' y n).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact monomial_mem_span_1 _ y β))
      (cutoff_le_span_relation_terms y n)
  have h_loc_7392 : ∀ E i f, P'.field E i f = P.field E i f := by
    intro E i f
    simp [GeneratingPointData.field, GeneratingPointData.polynomial_list_entry, hc, wed_100, hd]
  refine rank_bound_of_residue_field_minors (B' := B') (fun β (j : (Fin g → ν) × Fin g × L) => l j.2.2
    ⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y β)⟩) r fun 𝔪 _ => ?_
  set k := 𝔪.ResidueField
  let val : (Fin n → ι) → (Fin g → ν) × Fin g × L → B := fun β j => l j.2.2
    ⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y β)⟩
  let row : (Fin n → ι) → (Fin g → ν) × Fin g × L → k := fun β j => algebraMap B' k (algebraMap B B' (val β j))
  suffices hex : ∃ β : Fin r → Fin n → ι, LinearIndependent k fun b => row (β b) by
    obtain ⟨β, hβ⟩ := hex
    exact ⟨β, linear_independent_quotient_of_residue 𝔪 (fun b j => algebraMap B B' (val (β b) j)) hβ⟩
  set T := Fintype.linearCombination k row with h_arg_14208
  let mono : (Fin n → ι) → local_sq_error_cutoff_estimate B' y n := fun β => ⟨relation_term_combination y β, monomial_mem_span_1 B' y β⟩
  set π := Fintype.linearCombination k fun β => (1 : k) ⊗ₜ[B'] mono β with h_arg_5047
  set e₀ : 𝔪.Fiber (local_sq_error_cutoff_estimate B' y n) := (1 : k) ⊗ₜ[B'] (⟨y c₀ ^ n, coordinate_pow_mem y c₀ n⟩ : local_sq_error_cutoff_estimate B' y n)
  set U := Submodule.span k {e₀}
  have hτ : ∀ g' : local_sq_error_cutoff_estimate B' y n, (1 : k) ⊗ₜ[B'] g' ∈ LinearMap.range π := by
    intro g'
    have hg' : g' ∈ Submodule.span B' (Set.range mono) := h_loc_6873 ▸ Submodule.mem_top
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      exact ⟨Pi.single β 1, by simp [h_arg_5047]⟩
    | zero => simp
    | add x z _ _ hx hz =>
      rw [tmul_add]
      exact add_mem hx hz
    | smul a x _ hx =>
      rw [tmul_smul]
      exact (LinearMap.range π).smul_of_tower_mem a hx
  have hsurj : LinearMap.range π = ⊤ := by
    refine eq_top_iff.mpr fun q _ => ?_
    induction q using TensorProduct.inductionOn with
    | tmul a g' =>
      have e : a ⊗ₜ[B'] g' = a • ((1 : k) ⊗ₜ[B'] g') := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ a (hτ g')
    | add x z hx hz => exact add_mem (hx trivial) (hz trivial)
  have exists_det_difference_representation : LinearMap.ker T ≤ LinearMap.ker (U.mkQ ∘ₗ π) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    choose a ha using fun β => 𝔪.algebraMap_residueField_surjective (c β)
    obtain ⟨⟨d, hd⟩, hda⟩ := IsLocalization.exist_integer_multiples S Finset.univ a
    choose map_polynomial_family_comp h_ne_zero_1195 using fun β => hda β (Finset.mem_univ β)
    set s' : K := ∑ β, map_polynomial_family_comp β • relation_term_combination y β
    have h_mem_1375 : s' ∈ local_sq_error_cutoff_estimate B y n :=
      Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (monomial_mem_span_1 B y β)
    have h_mem_1395 : s' ∈ local_sq_error_cutoff_estimate B' y n := mem_local_estimate_of_extension y n h_mem_1375
    set scaled_product_le := algebraMap B' k (algebraMap B B' d)
    have hdk : scaled_product_le ≠ 0 := ((IsLocalization.map_units B' (⟨d, hd⟩ : S)).map (algebraMap B' k)).ne_zero
    have h_loc_14818 : ∀ β, algebraMap B' k (algebraMap B B' (map_polynomial_family_comp β)) = scaled_product_le * c β := by
      intro β
      rw [h_ne_zero_1195 β, Algebra.smul_def, map_mul, ha β]
    have com_102 : ∀ E i j, algebraMap B B' (l j ⟨_, P.mem_error_cutoff_succ hy E i c₀ h_mem_1375⟩) ∈ 𝔪 := by
      intro E i j
      have coefficient_linear_map_3 : l j ⟨_, P.mem_error_cutoff_succ hy E i c₀ h_mem_1375⟩ = ∑ β, map_polynomial_family_comp β * val β (E, i, j) := by
        have e : (⟨_, P.mem_error_cutoff_succ hy E i c₀ h_mem_1375⟩ : local_sq_error_cutoff_estimate B y (n + 2)) =
            ∑ β, map_polynomial_family_comp β • ⟨_, P.mem_error_cutoff_succ hy E i c₀ (monomial_mem_span_1 B y β)⟩ := by
          apply Subtype.ext
          simp [s', Finset.sum_div, smul_div_assoc, Finset.mul_sum]
        rw [e, map_sum]
        simp only [map_smul, smul_eq_mul]
        rfl
      have hT : ∑ β, c β * algebraMap B' k (algebraMap B B' (val β (E, i, j))) = 0 := by
        have := congrFun hc (E, i, j)
        rw [h_arg_14208, Fintype.linearCombination_apply] at this
        simpa [Finset.sum_apply, row] using this
      refine (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mp (?_ : algebraMap B' k _ = 0)
      rw [coefficient_linear_map_3, map_sum, map_sum]
      simp only [map_mul, h_loc_14818]
      rw [← mul_zero scaled_product_le, ← hT, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    obtain ⟨sp, commuting_matrix_polynomial_relation⟩ := hl
    have hmem : ∀ E i, y c₀ ^ (n + 2) * P.field E i (s' / y c₀ ^ n) ∈ 𝔪 • local_sq_error_cutoff_estimate B' y (n + 2) := by
      intro E i
      have e := congrArg (fun z : local_sq_error_cutoff_estimate B y (n + 2) => (z : K))
        (commuting_matrix_polynomial_relation ⟨_, P.mem_error_cutoff_succ hy E i c₀ h_mem_1375⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      rw [e]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← algebraMap_smul B' (l j _) ((sp j : K))]
      exact Submodule.smul_mem_smul (com_102 E i j) (mem_local_estimate_of_extension y (n + 2) (sp j).2)
    have h_mem_2210 : ∀ E i, P'.field E i (s' / y c₀ ^ n) ∈ 𝔪 • (exists_chart_for_parameter_fiber B' y c₀).toSubmodule := by
      intro E i
      have := cutoff_div_pow_mem_ideal_smul 𝔪 (hmem E i) c₀
      rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀)), ← h_loc_7392] at this
    have hD := differential_mem_ideal_smul hy P' hf 𝔪 ⟨s' / y c₀ ^ n, normalized_aeval_mem_chart_1 h_mem_1395 c₀⟩ h_mem_2210
    obtain ⟨sec, h_loc_11088⟩ := h_loc_2874 𝔪
    obtain ⟨r₀, hr₀⟩ := local_criterion_of_ideal_powers hy eval2_smul_of_is_homogeneous 𝔪 (fun k => hs (𝔪 ^ k)) (hi 𝔪) sec c₀ h_loc_11088 h_mem_1395 hD
    have h₀ := residue_tensor_eq_zero_of_mem_smul 𝔪
      ((⟨s', h_mem_1395⟩ : local_sq_error_cutoff_estimate B' y n) - r₀ • ⟨y c₀ ^ n, coordinate_pow_mem y c₀ n⟩) hr₀
    have h_loc_13658 : (⟨s', h_mem_1395⟩ : local_sq_error_cutoff_estimate B' y n) = ∑ β, algebraMap B B' (map_polynomial_family_comp β) • mono β := by
      apply Subtype.ext
      simp [s', mono, algebraMap_smul]
    have h₁ : ∑ β, algebraMap B B' (map_polynomial_family_comp β) • ((1 : k) ⊗ₜ[B'] mono β) = r₀ • e₀ := by
      rw [tmul_sub, tmul_smul, h_loc_13658, tmul_sum, sub_eq_zero] at h₀
      simpa only [tmul_smul] using h₀
    have hπ : scaled_product_le • π c = algebraMap B' k r₀ • e₀ := by
      rw [algebraMap_smul k r₀ e₀, ← h₁, h_arg_5047, Fintype.linearCombination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← algebraMap_smul k (algebraMap B B' (map_polynomial_family_comp β)), h_loc_14818, smul_smul]
    rw [Submodule.mem_span_singleton]
    refine ⟨scaled_product_le⁻¹ * algebraMap B' k r₀, ?_⟩
    rw [mul_smul, ← hπ, inv_smul_smul₀ hdk]
  have hQ : Module.finrank k (𝔪.Fiber (local_sq_error_cutoff_estimate B' y n)) = r + 1 :=
    (Ideal.finrank_fiber_eq_finrank (M := local_sq_error_cutoff_estimate B' y n) 𝔪).trans h_loc_13710
  have hU : Module.finrank k U ≤ 1 := by
    simpa using finrank_span_le_card ({e₀} : Set (𝔪.Fiber (local_sq_error_cutoff_estimate B' y n)))
  have hrange : Module.finrank k (LinearMap.range (U.mkQ ∘ₗ π)) = Module.finrank k (_ ⧸ U) := by
    rw [LinearMap.range_comp, hsurj, Submodule.map_top, Submodule.range_mkQ, finrank_top]
  have hq := Submodule.finrank_quotient_add_finrank U
  have hT := LinearMap.finrank_range_add_finrank_ker T
  have hS := LinearMap.finrank_range_add_finrank_ker (U.mkQ ∘ₗ π)
  have hmono := Submodule.finrank_mono exists_det_difference_representation
  rw [hrange] at hS
  have hrk : r ≤ Module.finrank k (LinearMap.range T) := by omega
  rw [h_arg_14208, Fintype.range_linearCombination] at hrk
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' k row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Module.finrank k (Submodule.span k (Set.range row)) = Fintype.card κ := by
    rw [← commuting_matrix_polynomial_relation, finrank_span_eq_card hli]
  let emb : Fin r ↪ κ := (Fin.castLEEmb (hcard ▸ hrk)).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨fun b => a (emb b), hli.comp emb emb.injective⟩

end w_arith.AbelianHeights_1
