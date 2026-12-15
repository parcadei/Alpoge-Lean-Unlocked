import P.SmoothDiscriminantChart_M72512
import P.WittInverseCoeffClearingCondition_M62833
import P.MatrixMeasureMulLe_M23272
import P.WittCoordinateExponentBound_M67809
import P.GradedWittAction_M49165
import P.FiltrationBreakpoints_M42678
import P.DistLeOfRareResidueError_M54789
import P.FgAdjoinAndIsTranscendenceBasis_M22837
import P.WeightEqSumCoordinates_M84748

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def GradedWittAction (Φ : ℤ → Submodule K S) (ω : (RelationTerm fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def Closed_1 (Φ : ℤ → Submodule K S) (ω : (RelationTerm fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), GradedWittAction Φ ω γ a → GradedWittAction Φ ω γ b →
    GradedWittAction Φ ω γ (a + b) ∧ GradedWittAction Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), GradedWittAction Φ ω γ a → GradedWittAction Φ ω γ' b →
    GradedWittAction Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (RelationTerm fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)}

private lemma witt_zero_bound (γ : ℤ) : GradedWittAction (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma GradedWittAction.mono (hΦ : Monotone Φ) (ha : GradedWittAction Φ ω γ a) (h : γ' ≤ γ) :
    GradedWittAction Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma GradedWittAction.add (hC : Closed_1 (p := p) Φ ω) (ha : GradedWittAction Φ ω γ a) (hb : GradedWittAction Φ ω γ b) :
    GradedWittAction Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma GradedWittAction.exi_106 (hC : Closed_1 (p := p) Φ ω) (ha : GradedWittAction Φ ω γ a) : GradedWittAction Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma GradedWittAction.product_coeff_of_nonneg_order (hC : Closed_1 (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : GradedWittAction Φ ω γ a) (hb : GradedWittAction Φ ω γ' b) (h : 0 ≤ γ') : GradedWittAction Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma GradedWittAction.closed_polynomial_locus (hC : Closed_1 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : GradedWittAction Φ ω γ b) : ∀ a : ℕ, GradedWittAction Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact witt_zero_bound γ
  | a + 1 => by
    have ih := GradedWittAction.closed_polynomial_locus hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.product_coeff_of_nonneg_order hC hΦ hb hγ).add hC hb)

private lemma GradedWittAction.closed_polynomial_family_bound (hC : Closed_1 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : GradedWittAction Φ ω γ b) :
    ∀ n : ℕ, GradedWittAction Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact witt_zero_bound γ
  | n + 1 => by
    have ih := GradedWittAction.closed_polynomial_family_bound hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.product_coeff_of_nonneg_order hC hΦ (hb.exi_106 hC) hγ).add hC (hb.exi_106 hC)

private lemma GradedWittAction.closed_polynomial_family_property (hC : Closed_1 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (Pol_101 S fun _ : κ => m + 1)} (hh : GradedWittAction Φ ω γ h) (e : ℤ)
    (n : ℕ) : GradedWittAction Φ ω γ (witt_power_term p h e (n + 1) - 1) := by
  have hA := hh.closed_polynomial_locus hC hΦ hγ e.toNat
  have hB := (hh.closed_polynomial_family_bound hC hΦ hγ n).closed_polynomial_locus hC hΦ hγ (-e).toNat
  have eq : witt_power_term p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [witt_power_term]
    ring
  rw [eq]
  exact hA.add hC ((hA.product_coeff_of_nonneg_order hC hΦ hB hγ).add hC hB)

omit [Fact p.Prime] in
private lemma support_polynomial_top_coeff {o : κ} {j : ℕ} (hj : j < m + 1) :
    (exists_universal_support_polynomial p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : RelationTerm fun _ : κ => m + 1) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma universal_support_graded_action (bounded_field_representation_one : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : GradedWittAction Φ ω γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [support_polynomial_top_coeff hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : RelationTerm fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using bounded_field_representation_one
  · exact zero_mem _

private lemma graded_witt_action_map_const {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    GradedWittAction Φ ω γ (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section AnalyticLocalSection
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (RelationTerm fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma chart_subset_local_ring {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma closed_polynomial_family_estimate (hC : Closed_1 (p := p) Φ ω) (hΦ : Monotone Φ) (bounded_field_representation_one : (1 : S) ∈ Φ 0)
    {Γ h_arg_14222 h_arg_3087 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (h_lt_1224 : h_arg_3087 ≤ 0)
    (h_arg_7713 : 0 ≤ Γ + h_arg_3087) {x : WittCoordinateLift p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, GradedWittAction Φ ω h_arg_14222 (WittVector.map C (x l))) (hu : GradedWittAction Φ ω h_arg_3087 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    GradedWittAction Φ ω (h_arg_14222 + (Γ + h_arg_3087))
      (deform_witt_coordinates p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : GradedWittAction Φ ω Γ (exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)) := universal_support_graded_action bounded_field_representation_one hω _
  have hh : GradedWittAction Φ ω (Γ + h_arg_3087) ((δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact witt_zero_bound _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (universal_support_graded_action bounded_field_representation_one hω _)
  have hW := hh.closed_polynomial_family_property hC hΦ h_arg_7713 (e l) n
  rw [deform_witt_coordinates, chart_subset_local_ring]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.product_coeff_of_nonneg_order hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end AnalyticLocalSection

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma coeff_eval_shift_eq_sum (x : WittCoordinateLift p ι S) (ζ : WittCoordinateLift p ι (Pol_101 S fun _ : Option ι => m + 1))
    (Q : AnalyticCoordinateData K (m + 1) ι) (J : Mat_100 fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (Pol_101 S fun _ : ι => m + 1) →ₐ[S] Pol_101 S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : WittCoordinateLift p ι (Pol_101 S fun _ : ι => m + 1) :=
    WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x + exists_universal_support_polynomial p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have h_loc_18213 : ∀ v : RelationTerm fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have trace_bound_of_entry_bounds : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          support_polynomial_top_coeff i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) trace_bound_of_entry_bounds
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : RelationTerm (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : AnalyticCoordinateData K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact h_loc_18213 v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma index_eq_finsupp_weight {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : RelationTerm (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private lemma weight_nonneg_of_depth_bound {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : Mat_100 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : RelationTerm (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma nonneg_and_mem_of_ne_zero {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma pow_ratio_le_weighted_ratio {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem shift_polynomial_criterion : witt_term_polynomial_degree_condition := by
  intro special_linear hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu₁ h_le_2504
    J blo_104
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', h_loc_2743, ha'⟩, hx, -⟩ := h_loc_4613
  have h_loc_540 : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [h_loc_2743, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← h_loc_540] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, bounded_field_representation_one, h_arg_8949, -, -, -, -, -⟩ := special_linear p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : WittCoordinateLift p ι (Pol_101 S fun _ : Option ι => m + 1) := fun l =>
    deform_witt_coordinates p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : witt_lift_polynomial p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have exists_ad_nilpotent_eigenvector_of_row_pairings : deform_witt_coordinates p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [witt_lift_polynomial, exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [hP, coeff_eval_shift_eq_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (RelationTerm fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have h_loc_21303 : Finsupp.weight ω J = (index p m Γ J : ℤ) := (index_eq_finsupp_weight (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast blo_104
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have h_loc_3161 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have h_le_3445 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨h_arg_942, h_arg_13829, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ h_loc_3161 h_le_3445
  have hC₁ : Closed_1 (p := p) Φ₁ ω := ⟨h_arg_942, h_arg_13829⟩
  have h_loc_14915 : ∀ s : WittVector p S, GradedWittAction Φ₁ ω 0 (WittVector.map C s) := fun s =>
    graded_witt_action_map_const fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, GradedWittAction Φ₁ ω Γ (ζ l) := fun l =>
    (closed_polynomial_family_estimate hC₁ hΦ₁ h_loc_3161 (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => h_loc_14915 _) (h_loc_14915 _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨h_arg_14724, -⟩ := nonneg_and_mem_of_ne_zero hv₁ h0
  have hI := index_eq_finsupp_weight (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at h_arg_14724
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have hei_109 : (shift p m x Q).coeff I ∈ 𝔅 := h_le_2504 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else witt_evaluation_submodule p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have h_loc_16173 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using bounded_field_representation_one
  have h_le_788 : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact h_arg_8949 _ _ y z hy hz
  obtain ⟨h_arg_13563, h_arg_10326, h_mem_2138⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ h_loc_16173 h_le_788
  have hC₂ : Closed_1 (p := p) Φ₂ ω := ⟨h_arg_13563, h_arg_10326⟩
  have h_loc_12707 : ∀ s : WittVector p S, bounded_adjoin_representation p K (m + 1) w c s →
      GradedWittAction Φ₂ ω (-1) (WittVector.map C s) := fun s hs => graded_witt_action_map_const fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (pow_ratio_le_weighted_ratio hp) (hs j (by omega))
  have hζ₂ : ∀ l, GradedWittAction Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    closed_polynomial_family_estimate hC₂ hΦ₂ h_loc_16173 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => h_loc_12707 _ (hx l).1) (h_loc_12707 _ ha') e hδ1 n l
  have hv₂ := h_mem_2138 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, h_arg_14301⟩ := nonneg_and_mem_of_ne_zero hv₂ h0
  have hw₀ := weight_nonneg_of_depth_bound (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have exists_weighted_homogeneous_monic_relation : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul hei_109 (hmono exists_weighted_homogeneous_monic_relation h_arg_14301)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

lemma PolynomialSubstitution_10.bounded_witt_combination (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : bounded_adjoin_representation p K (m + 1) w c u) (hu₁ : bounded_adjoin_representation p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      witt_evaluation_submodule p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := special_linear p K (m + 1) η S w
  have h_loc_16223 := PolynomialSubstitution_10.pow_mem_witt_evaluation special_linear (m + 1) w (PolynomialSubstitution_10.constant_coefficient_power special_linear m c w hu) N
  have h_loc_18390 : (δ : S) ∈ witt_evaluation_submodule p K (m + 1) w 0 := by
    have := PolynomialSubstitution_10.int_cast_mem_witt_evaluation special_linear (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_loc_18390 (PolynomialSubstitution_10.constant_coefficient_power special_linear m c w hu₁)
  have hrj := PolynomialSubstitution_10.pow_mem_witt_evaluation special_linear (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_loc_16223
  refine hmono ?_ (hmul _ _ _ _ h_loc_16223 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem polynomial_filtration_property_holds : polynomial_growth_condition_16 := by
  intro special_linear hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu1 hei_109
    J blo_104
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hlo_105, hUx, -⟩ := h_loc_4613
  obtain ⟨R, h_loc_23653, hR⟩ := hT
  have h_loc_15644 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : bounded_adjoin_representation p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_arg_4404⟩ := hlo_105
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (special_linear p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set lie_word_bound_condition := witt_lift_polynomial p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_loc_13165
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_loc_13165]
    simp [Polynomial.eval_finset_sum, PolynomialSubstitution_10.sum_zero_pow_eq_one (Nat.succ_pos B)]
  have key := PolynomialSubstitution_10.witt_coordinate_exponent_bound (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_loc_15644
  have h_loc_16179 := PolynomialSubstitution_10.coefficient_eq_zero_of_index_le (Ideal.Quotient.eq.mp key) blo_104
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_loc_16179
  have hL := PolynomialSubstitution_10.witt_adjoin_polynomial_bound special_linear (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF lie_word_bound_condition J blo_104 hei_109
    (PolynomialSubstitution_10.bounded_witt_combination special_linear w u u₁ hlo_105.1 hu₁ h_loc_15644)
  have hW := PolynomialSubstitution_10.weight_filtration_substitution (b := B) (D := D) (θ := θ) h_loc_15644 R h_loc_23653 u u' t y J
    (lt_of_le_of_lt (PolynomialSubstitution_10.adjoint_span_bound_le_index hΓ J) blo_104)
  rw [h_loc_16179] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * lie_word_bound_condition.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (PolynomialSubstitution_10.witt_atlas_of_coordinates p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (PolynomialSubstitution_10.witt_atlas_of_coordinates p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * lie_word_bound_condition.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((special_linear p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem polynomial_lifting_condition_holds_2 : polynomial_homogeneity_of_phase_action := fun span sub lin =>
  prime_matrix_condition_of_elimination span
    (endpoint_estimate_condition_holds span lin (polynomial_transform_estimate sub)
        (polynomial_atlas_condition_holds_3 span sub (mul_114 span sub)))
    (shift_polynomial_criterion span sub) (polynomial_filtration_property_holds span sub)

end w_arith.FixedDegree_1
