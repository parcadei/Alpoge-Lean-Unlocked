module
public import P.RegularLevelLogBounds_M05702

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace weighted_valuation_extension
open IsLocalRing integral_dual_tangent_family_criterion
open scoped NNReal

section local_section_analytic_derivative_condition_1
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem exists_common_valuation_denominator_1 {σ : Type} (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : MvPolynomial σ u.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map u.valuationSubring.subtype ∧ ∃ d, u (Q.coeff d : K) = 1 := by
  classical
  have eva_108 : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => u (P.coeff d)) eva_108
  set c := P.coeff d₀ with h_arg_12545
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 h₀
  have hpos : 0 < u c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff u).2 hc0)
  have hle : ∀ d, u (P.coeff d) ≤ u c := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact hmax d (MvPolynomial.mem_support_iff.2 hd)
  have hmem : MvPolynomial.C c⁻¹ * P ∈ Set.range (MvPolynomial.map u.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    show u ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (hle d)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨c, Q, hc0, ?_, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ K => p.coeff d₀) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_arg_12545] at this
    change u (u.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end local_section_analytic_derivative_condition_1

section Tower
variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0)

def valuation_subring_map : (v.comap (algebraMap E F)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap E F).comp (v.comap (algebraMap E F)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap E F (a : E)) ≤ 1
      exact a.2

theorem valuation_subring_map_coe (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((valuation_subring_map (E := E) v a : v.valuationSubring) : F) = algebraMap E F a := rfl

instance : IsLocalHom (valuation_subring_map (E := E) v) := ⟨fun a ha => by
  rw [integral_dual_tangent_family_criterion.is_unit_iff_finite_place_eq_one] at ha ⊢
  exact ha⟩

def residue_subfield : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (valuation_subring_map (E := E) v)).fieldRange

theorem mem_residue_subfield {y : ResidueField v.valuationSubring} :
    y ∈ residue_subfield (E := E) v ↔ ∃ a, residue _ (valuation_subring_map (E := E) v a) = y := by
  rw [residue_subfield, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def residue_subfield_hom : (v.comap (algebraMap E F)).valuationSubring →+* residue_subfield (E := E) v :=
  (ResidueField.map (valuation_subring_map (E := E) v)).rangeRestrictField.comp (residue _)

theorem valuation_subring_map_coercion (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((residue_subfield_hom (E := E) v a : residue_subfield (E := E) v) : ResidueField v.valuationSubring) = residue _ (valuation_subring_map (E := E) v a) :=
  ResidueField.map_residue _ _

theorem comap_valuation_subring_map (a : (v.comap (algebraMap E F)).valuationSubring) :
    residue_subfield_hom (E := E) v a = 0 ↔ v (algebraMap E F a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, valuation_subring_map_coercion, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, valuation_subring_map_coe]

theorem algebraic_independent_of_residues {ι : Type} (y : ι → F) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (residue_subfield (E := E) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent E y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra eva_108
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := exists_common_valuation_denominator_1 (v.comap (algebraMap E F)) P eva_108
  let y' : ι → v.valuationSubring := fun i => ⟨y i, hy i⟩
  have hcoe : ((MvPolynomial.eval₂ (valuation_subring_map (E := E) v) y' Q : v.valuationSubring) : F) =
      MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (valuation_subring_map (E := E) v) y' Q
  have hres : residue _ (MvPolynomial.eval₂ (valuation_subring_map (E := E) v) y' Q) =
      MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (residue_subfield_hom (E := E) v)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap E F)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (residue_subfield_hom (E := E) v)) = 0 := by
    rw [← hres, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, hcoe, h0, map_zero]
    exact zero_lt_one
  have h2 := congrArg (fun p : MvPolynomial ι (residue_subfield (E := E) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [comap_valuation_subring_map] at h2
  exact (ne_of_lt h2) hd

end Tower

theorem transcendence_basis_of_dual_tangents {K : Type} [Field K] [Algebra base_field K] {n : ℕ} {y : Fin n → K}
    (h : Dua_100 base_field y) : IsTranscendenceBasis base_field y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem stalk_closed_point_to_apply {F : Type} [Field F] [Algebra base_field F] {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : IntegralValuationPresentation s.v v T) (c : base_field) : v (algebraMap base_field F c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem valuation_presentation_generator_le_one {F : Type} [Field F] [Algebra base_field F] {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : IntegralValuationPresentation s.v v T) (i : Fin G) : v (T i) ≤ 1 := by
  classical
  have h := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  refine Finset.sup_le fun d _ => ?_
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

end weighted_valuation_extension

open weighted_valuation_extension integral_dual_tangent_family_criterion IsLocalRing in
public theorem valuation_extension_condition_69 : extension_hypothesis_3 := by
  intro h_le_6850 E F _ _ _ _ _ _ s v g G x T hx hT hG
  classical
  have hc : ∀ c, v (algebraMap base_field F c) = s.v c := stalk_closed_point_to_apply hG
  have pol_110 : ∀ i, v (T i) ≤ 1 := valuation_presentation_generator_le_one hG
  have h_le_8571 : regular_level_log_bounds s v hc ≤ residue_subfield (E := E) v := by
    intro y hy
    obtain ⟨c, rfl⟩ := (mem_residue_image_iff s v hc).1 hy
    refine (mem_residue_subfield v).2 ⟨⟨algebraMap base_field E c, ?_⟩, ?_⟩
    · show v (algebraMap E F (algebraMap base_field E c)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply, hc]
      exact c.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply base_field E F c).symm
  set k := regular_level_log_bounds s v hc
  set K := residue_subfield (E := E) v
  letI : Algebra k K := (Subfield.inclusion h_le_8571).toAlgebra
  haveI : IsScalarTower k K (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : Algebra.trdeg base_field E = g := by
    rw [← (transcendence_basis_of_dual_tangents hx).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hF : Algebra.trdeg base_field F = G := by
    rw [← (transcendence_basis_of_dual_tangents hT).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hEF : (g : Cardinal) + Algebra.trdeg E F = G := by
    rw [← hE, ← hF]; exact trdeg_add_eq base_field E (A := F)
  have hκ : (G : Cardinal) ≤ Algebra.trdeg k (ResidueField v.valuationSubring) := by
    simpa using (residue_independent_of_gauss_norm s v hc T pol_110 hG).cardinalMk_le_trdeg
  have h_le_1784 : Algebra.trdeg K (ResidueField v.valuationSubring) ≤ Algebra.trdeg E F := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := algebraic_independent_of_residues (E := E) v (fun z => ((a z : v.valuationSubring) : F))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have log_height_add_le_of_finrank_le := trdeg_add_eq k K (A := ResidueField v.valuationSubring)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k K := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans ((Cardinal.natCast_lt_aleph0 (n := g))))
    have hfin : Algebra.trdeg E F < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans hEF.le) ((Cardinal.natCast_lt_aleph0 (n := G)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (h_le_1784.trans_lt hfin)
    rw [hm] at hEF h_le_1784
    rw [hm'] at h_le_1784 log_height_add_le_of_finrank_le
    rw [hn] at hlt log_height_add_le_of_finrank_le
    rw [← log_height_add_le_of_finrank_le] at hκ
    norm_cast at hEF h_le_1784 hlt hκ
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k K
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : K) := hS'.1.comp f f.injective
  choose a ha using fun i => (mem_residue_subfield (E := E) v).1 (f i : S').1.2
  set T' : Fin g → E := fun i => ((a i : (v.comap (algebraMap E F)).valuationSubring) : E)
  have h_le_6995 : ∀ i, v ((algebraMap E F ∘ T') i) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k (residue_coordinates_1 v (algebraMap E F ∘ T') h_le_6995) := by
    have := hz.map' (f := IsScalarTower.toAlgHom k K (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have h_loc_23403 := presentation_of_residue_independence s v hc _ h_le_6995 hres
  have hGE : IntegralValuationPresentation s.v (v.comap (algebraMap E F)) T' := fun P => by
    rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
    exact h_loc_23403 P
  have hind : AlgebraicIndependent base_field T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h0 := hGE P
    rw [hP, map_zero] at h0
    by_contra eva_108
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
    have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h0] at hle
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le'))
  exact ⟨T', ((h_le_6850 base_field E g x).2.2 hx).2.1 T' hind, hGE⟩

end w_arith.AbelianHeights_1.Dual
