module
public import P.LiftOfValuationAndNonresonance_M38405
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.integral_dual_tangent_family_criterion
open IsLocalRing
open scoped NNReal

section Units
variable {K : Type} [Field K] (w : Valuation K ℝ≥0)

theorem is_unit_iff_finite_place_eq_one (a : w.valuationSubring) : IsUnit a ↔ w (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : w.valuationSubring) : K) ≤ 1 := (u : w.valuationSubring).2
    have h2 : w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : K) ≤ 1 :=
      ((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring).2
    have h3 : w ((u : w.valuationSubring) : K) *
        w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : K) = 1 := by
      rw [← map_mul]
      have := congrArg (fun x : w.valuationSubring => (x : K)) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [this, map_one]
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_nonneg_of_lt_one_left (by simp) hlt h2
    rw [h3] at this
    exact lt_irrefl _ this
  · intro h
    have ha : (a : K) ≠ 0 := fun h0 => by simp [h0] at h
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]
    · simp [ha]

theorem residue_eq_zero_iff_val_lt_one (a : w.valuationSubring) :
    residue w.valuationSubring a = 0 ↔ w (a : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_finite_place_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (show w (a : K) ≤ 1 from a.2) h, ne_of_lt⟩

theorem valuation_eq_one_of_residue_ne_zero_3 (a : w.valuationSubring) (h : residue w.valuationSubring a ≠ 0) : w (a : K) = 1 :=
  le_antisymm a.2 (not_lt.1 fun hlt => h ((residue_eq_zero_iff_val_lt_one w a).2 hlt))

end Units

section local_section_analytic_derivative_condition_1
variable (s : AbsoluteValueExtensionPoint)

theorem exists_common_valuation_denominator_1 {ι σ : Type} [Fintype ι] (P : ι → MvPolynomial σ base_field) (h : ∃ i, P i ≠ 0) :
    ∃ (c : base_field) (Q : ι → MvPolynomial σ s.v.valuationSubring), c ≠ 0 ∧
      (∀ i, P i = MvPolynomial.C c * (Q i).map s.v.valuationSubring.subtype) ∧
      ∃ i d, s.v ((Q i).coeff d : base_field) = 1 := by
  classical
  let S : Finset (Σ _ : ι, σ →₀ ℕ) := Finset.univ.sigma fun i => (P i).support
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hi
    exact ⟨⟨i, d⟩, by simp [S, MvPolynomial.mem_support_iff, hd]⟩
  obtain ⟨⟨i₀, d₀⟩, h₀, hmax⟩ := S.exists_max_image (fun x => s.v ((P x.1).coeff x.2)) hS
  set c := (P i₀).coeff d₀ with h_arg_12545
  have hc0 : c ≠ 0 := by simpa [S, MvPolynomial.mem_support_iff] using h₀
  have hpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff s.v).2 hc0)
  have hle : ∀ i d, s.v ((P i).coeff d) ≤ s.v c := fun i d => by
    by_cases hd : (P i).coeff d = 0
    · simp [hd]
    · exact hmax ⟨i, d⟩ (by simp [S, MvPolynomial.mem_support_iff, hd])
  have hmem : ∀ i, ∃ Q : MvPolynomial σ s.v.valuationSubring,
      Q.map s.v.valuationSubring.subtype = MvPolynomial.C c⁻¹ * P i := by
    intro i
    have : MvPolynomial.C c⁻¹ * P i ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
      refine ⟨⟨_, ?_⟩, rfl⟩
      show s.v ((MvPolynomial.C c⁻¹ * P i).coeff d) ≤ 1
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ hpos).2 (hle i d)
    obtain ⟨Q, hQ⟩ := this
    exact ⟨Q, hQ⟩
  choose Q hQ using hmem
  refine ⟨c, Q, hc0, fun i => ?_, i₀, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ base_field => p.coeff d₀) (hQ i₀)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_arg_12545] at this
    change s.v (s.v.valuationSubring.subtype ((Q i₀).coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end local_section_analytic_derivative_condition_1

section Constants
variable {F : Type} [Field F] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap base_field F c) = s.v c)

def polynomial_constant_hom : s.v.valuationSubring →+* v.valuationSubring :=
  ((algebraMap base_field F).comp s.v.valuationSubring.subtype).codRestrict v.valuationSubring
    fun a => by
      show v (algebraMap base_field F (a : base_field)) ≤ 1
      rw [hc]; exact a.2

theorem coe_constant_hom (a : s.v.valuationSubring) :
    ((polynomial_constant_hom s v hc a : v.valuationSubring) : F) = algebraMap base_field F a := rfl

instance : IsLocalHom (polynomial_constant_hom s v hc) := ⟨fun a ha => by
  rw [is_unit_iff_finite_place_eq_one] at ha ⊢
  rwa [coe_constant_hom, hc] at ha⟩

def regular_level_log_bounds : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (polynomial_constant_hom s v hc)).fieldRange

theorem mem_residue_image_iff {y : ResidueField v.valuationSubring} :
    y ∈ regular_level_log_bounds s v hc ↔ ∃ c : s.v.valuationSubring, residue _ (polynomial_constant_hom s v hc c) = y := by
  rw [regular_level_log_bounds, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def reduce : s.v.valuationSubring →+* regular_level_log_bounds s v hc :=
  (ResidueField.map (polynomial_constant_hom s v hc)).rangeRestrictField.comp (residue _)

theorem reduce_constant_eq_residue (c : s.v.valuationSubring) :
    ((reduce s v hc c : regular_level_log_bounds s v hc) : ResidueField v.valuationSubring) =
      residue _ (polynomial_constant_hom s v hc c) :=
  ResidueField.map_residue _ _

theorem reduction_surjective : Function.Surjective (reduce s v hc) := by
  rintro ⟨y, hy⟩
  obtain ⟨c, rfl⟩ := (mem_residue_image_iff s v hc).1 hy
  exact ⟨c, Subtype.ext (reduce_constant_eq_residue s v hc c)⟩

theorem reduce_eq_zero_iff (c : s.v.valuationSubring) : reduce s v hc c = 0 ↔ s.v (c : base_field) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, reduce_constant_eq_residue, residue_eq_zero_iff_val_lt_one, coe_constant_hom, hc]

variable {σ : Type}

theorem residue_eval2_eq_aeval_map_reduce (x : σ → v.valuationSubring) (P : MvPolynomial σ s.v.valuationSubring) :
    residue _ (MvPolynomial.eval₂ (polynomial_constant_hom s v hc) x P) =
      MvPolynomial.aeval (fun i => residue _ (x i)) (P.map (reduce s v hc)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1

theorem coe_aeval_valuation_subring (x : σ → v.valuationSubring) (P : MvPolynomial σ s.v.valuationSubring) :
    ((MvPolynomial.eval₂ (polynomial_constant_hom s v hc) x P : v.valuationSubring) : F) =
      MvPolynomial.aeval (fun i => (x i : F)) (P.map s.v.valuationSubring.subtype) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (polynomial_constant_hom s v hc) x P

end Constants

section Gauss
variable {F : Type} [Field F] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap base_field F c) = s.v c) {g : ℕ}

abbrev residue_coordinates_1 (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) : Fin g → ResidueField v.valuationSubring :=
  fun i => residue v.valuationSubring ⟨T i, hT i⟩

theorem coe_eval_valuation_subring (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1)
    (P : MvPolynomial (Fin g) s.v.valuationSubring) :
    ((MvPolynomial.eval₂ (polynomial_constant_hom s v hc) (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P :
      v.valuationSubring) : F) = MvPolynomial.aeval T (P.map s.v.valuationSubring.subtype) :=
  coe_aeval_valuation_subring s v hc _ P

theorem presentation_of_residue_independence (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1)
    (h : AlgebraicIndependent (regular_level_log_bounds s v hc) (residue_coordinates_1 v T hT)) : IntegralValuationPresentation s.v v T := by
  intro P
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨c, Q, hc0, hPQ, _, d, hd⟩ := exists_common_valuation_denominator_1 s (fun _ : Unit => P) ⟨(), hP⟩
  have hPR : P = MvPolynomial.C c * (Q ()).map s.v.valuationSubring.subtype := hPQ ()
  have com_102 : v (MvPolynomial.aeval T ((Q ()).map s.v.valuationSubring.subtype)) = 1 := by
    rw [← coe_eval_valuation_subring s v hc T hT]
    refine valuation_eq_one_of_residue_ne_zero_3 v _ fun h0 => ?_
    rw [residue_eval2_eq_aeval_map_reduce] at h0
    have h1 := (algebraicIndependent_iff.1 h) _ h0
    have h2 := congrArg (fun p : MvPolynomial (Fin g) (regular_level_log_bounds s v hc) => p.coeff d) h1
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [reduce_eq_zero_iff, hd] at h2
    exact lt_irrefl _ h2
  have hcoeff : ∀ d', s.v (P.coeff d') = s.v c * s.v ((Q ()).coeff d' : base_field) := fun d' => by
    rw [hPR, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul] <;> rfl
  conv_lhs => rw [hPR, map_mul, MvPolynomial.aeval_C, map_mul, com_102, mul_one, hc]
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero] at this
    exact hc0 ((Valuation.zero_iff s.v).1 this.symm)
  · rw [hcoeff, hd, mul_one]
  · rw [hcoeff]
    exact mul_le_of_le_one_right (by simp) ((Q ()).coeff d').2

theorem residue_independent_of_gauss_norm (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (hG : IntegralValuationPresentation s.v v T) :
    AlgebraicIndependent (regular_level_log_bounds s v hc) (residue_coordinates_1 v T hT) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ (reduction_surjective s v hc) Q
  by_contra eva_108
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
  rw [MvPolynomial.coeff_map, Ne, reduce_eq_zero_iff, not_lt] at hd
  have h0 := (residue_eval2_eq_aeval_map_reduce s v hc (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P).trans hQ
  rw [residue_eq_zero_iff_val_lt_one, coe_eval_valuation_subring s v hc T hT, hG] at h0
  have hle : s.v ((P.coeff d : s.v.valuationSubring) : base_field) ≤
      ((P.map s.v.valuationSubring.subtype).support.sup fun d =>
        s.v ((P.map s.v.valuationSubring.subtype).coeff d)) := by
    refine Finset.le_sup_of_le (b := d) ?_ (le_of_eq (by rw [MvPolynomial.coeff_map] <;> rfl))
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h1
    have : s.v ((P.coeff d : s.v.valuationSubring) : base_field) = 0 := by
      rw [show ((P.coeff d : s.v.valuationSubring) : base_field) = s.v.valuationSubring.subtype (P.coeff d)
        from rfl, h1, map_zero]
    rw [this] at hd
    exact absurd hd (by simp)
  exact lt_irrefl _ (lt_of_le_of_lt (hd.trans hle) h0)

theorem residue_field_adjoin_eq (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (hB : Dua_100 base_field T)
    (hG : IntegralValuationPresentation s.v v T) :
    FiniteDimensional (IntermediateField.adjoin (regular_level_log_bounds s v hc) (Set.range (residue_coordinates_1 v T hT)))
      (ResidueField v.valuationSubring) := by
  classical
  set E := IntermediateField.adjoin (regular_level_log_bounds s v hc) (Set.range (residue_coordinates_1 v T hT))
  set K := IntermediateField.adjoin base_field (Set.range T)
  haveI : FiniteDimensional K F := hB.2
  have hind := residue_independent_of_gauss_norm s v hc T hT hG
  have h_loc_12020 : ∀ P : MvPolynomial (Fin g) (regular_level_log_bounds s v hc), MvPolynomial.aeval (residue_coordinates_1 v T hT) P ∈ E :=
    fun P => IntermediateField.algebra_adjoin_le_adjoin _ _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt
    (rank_le (n := Module.finrank K F) fun S hS => ?_) (Cardinal.natCast_lt_aleph0 (n := Module.finrank K F)))
  choose x hx using fun y : S => residue_surjective (y : ResidueField v.valuationSubring)
  suffices hli : LinearIndependent K fun y : S => ((x y : v.valuationSubring) : F) by
    simpa using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro a ha y₀
  by_contra hy₀
  have h_loc_19293 : ∀ y, ∃ N D : MvPolynomial (Fin g) base_field, MvPolynomial.aeval T D ≠ 0 ∧
      (a y : F) * MvPolynomial.aeval T D = MvPolynomial.aeval T N := by
    intro y
    obtain ⟨r, hr, t, ht, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (a y).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨N, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨D, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases hD : MvPolynomial.aeval T D = 0
    · exact ⟨0, 1, by simp, by simp [he, hD]⟩
    · exact ⟨N, D, hD, by rw [he, div_mul_cancel₀ _ hD]⟩
  choose N D hD h_loc_9999 using h_loc_19293
  let B : S → MvPolynomial (Fin g) base_field := fun y => N y * ∏ y' ∈ Finset.univ.erase y, D y'
  have hB' : ∀ y, MvPolynomial.aeval T (B y) = (a y : F) * ∏ y', MvPolynomial.aeval T (D y') := by
    intro y
    simp only [B]
    rw [map_mul, map_prod, ← h_loc_9999, mul_assoc]
    exact congrArg _ (Finset.mul_prod_erase _ (fun y' => MvPolynomial.aeval T (D y')) (Finset.mem_univ y))
  have height_bound_prod : ∏ y', MvPolynomial.aeval T (D y') ≠ 0 := Finset.prod_ne_zero_iff.2 fun y' _ => hD y'
  have hsum : ∑ y, MvPolynomial.aeval T (B y) * ((x y : v.valuationSubring) : F) = 0 := by
    simp only [hB']
    have := congrArg (fun z => (∏ y', MvPolynomial.aeval T (D y')) * z) ha
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, Finset.mul_sum, mul_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h_exists_12 : ∃ y, B y ≠ 0 := ⟨y₀, fun h0 => by
    have := hB' y₀
    rw [h0, map_zero] at this
    exact mul_ne_zero (fun h => hy₀ (ZeroMemClass.coe_eq_zero.1 h)) height_bound_prod this.symm⟩
  obtain ⟨c, Q, hc0, h_loc_22689, y₁, d, hd⟩ := exists_common_valuation_denominator_1 s B h_exists_12
  have h1 : ∀ y, MvPolynomial.aeval T (B y) = algebraMap base_field F c *
      ((MvPolynomial.eval₂ (polynomial_constant_hom s v hc) (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) :
        v.valuationSubring) : F) := fun y => by
    rw [coe_eval_valuation_subring s v hc T hT, h_loc_22689 y, map_mul, MvPolynomial.aeval_C]
  have h_loc_9746 : ∑ y, ((MvPolynomial.eval₂ (polynomial_constant_hom s v hc)
      (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) : v.valuationSubring) : F) *
        ((x y : v.valuationSubring) : F) = 0 := by
    have h2 : algebraMap base_field F c * ∑ y, ((MvPolynomial.eval₂ (polynomial_constant_hom s v hc)
        (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) : v.valuationSubring) : F) *
          ((x y : v.valuationSubring) : F) = 0 := by
      rw [Finset.mul_sum, ← hsum]
      exact Finset.sum_congr rfl fun y _ => by rw [h1, mul_assoc]
    exact (mul_eq_zero.1 h2).resolve_left ((map_ne_zero _).2 hc0)
  have h_mem_1615 : ∑ y, MvPolynomial.eval₂ (polynomial_constant_hom s v hc)
      (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) * x y = 0 := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    exact h_loc_9746
  have hres : ∑ y, (⟨MvPolynomial.aeval (residue_coordinates_1 v T hT) ((Q y).map (reduce s v hc)), h_loc_12020 _⟩ : E) •
      (y : ResidueField v.valuationSubring) = 0 := by
    have := congrArg (residue v.valuationSubring) h_mem_1615
    rw [map_sum, map_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) this
    rw [map_mul, residue_eval2_eq_aeval_map_reduce, hx y, Algebra.smul_def] <;> rfl
  have h3 := congrArg Subtype.val ((Fintype.linearIndependent_iff.1 hS) _ hres y₁)
  have h4 := (algebraicIndependent_iff.1 hind) _ h3
  have h5 := congrArg (fun p : MvPolynomial (Fin g) (regular_level_log_bounds s v hc) => p.coeff d) h4
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h5
  rw [reduce_eq_zero_iff, hd] at h5
  exact lt_irrefl _ h5

end Gauss

end w_arith.AbelianHeights_1.Dual.integral_dual_tangent_family_criterion
