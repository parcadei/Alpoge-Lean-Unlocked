module
public import P.RationalLocalHeight_M36898
import P.LogHeightBaseChange_M06849

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.IntegralHeights

open MvPolynomial NumberField Height Module WeightedCoefficientTable

section Field

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

lemma aeval_derivative_minpoly_ne_zero (exists_rational_intertwiner_of_weight_vanishing : L) :
    Polynomial.aeval exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ exists_rational_intertwiner_of_weight_vanishing)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable ℚ exists_rational_intertwiner_of_weight_vanishing).aeval_derivative_ne_zero (minpoly.aeval ℚ exists_rational_intertwiner_of_weight_vanishing)

lemma rational_local_height_le_log_abs {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {z : ℤ}
    (hz : z ≠ 0) : rational_local_height S z ≤ Real.log |(z : ℝ)| := by
  have hdvd : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∏ q ∈ T, q ^ padicValNat q z.natAbs ∣ z.natAbs := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have hpp : p.Prime := hT p (Finset.mem_insert_self p T)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ pow_padicValNat_dvd (ih hT')
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp (hT' q hq)).mpr ?_)
      rintro rfl
      exact hp hq
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hd := hdvd S hS
  have hle : ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  have h_loc_1839 : (0 : ℝ) < ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  have exh_100 : rational_local_height S z = Real.log ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold rational_local_height
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Nat.cast_pow, Real.log_pow, padicValRat.of_int]
      simp [padicValInt]
    · intro q hq
      have := (hS q hq).pos
      positivity
  rw [exh_100, show |(z : ℝ)| = (z.natAbs : ℝ) by simp]
  exact Real.log_le_log h_loc_1839 hle

lemma rational_local_height_nat_abs (S : Finset ℕ) (z : ℤ) :
    rational_local_height S z = rational_local_height S (z.natAbs : ℤ) := by
  unfold rational_local_height
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [padicValRat.of_int, padicValRat.of_int]
  simp [padicValInt, Int.natAbs_abs]

lemma rational_local_height_neg_one (S : Finset ℕ) : rational_local_height S (-1) = 0 := by
  unfold rational_local_height
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [padicValRat.neg]

lemma exists_generator_with_controlled_index {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {c₀ : ℕ} {exists_rational_intertwiner_of_weight_vanishing : L}
    (h_loc_3150 : IntermediateField.adjoin ℚ {exists_rational_intertwiner_of_weight_vanishing} = ⊤)
    (hint : ∃ θ : 𝓞 L, exists_rational_intertwiner_of_weight_vanishing = θ ∧ ∀ q ∈ S, padicValNat q
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) :
    rational_local_height S (Algebra.norm ℚ (algebraMap L L'
        (Polynomial.aeval exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ exists_rational_intertwiner_of_weight_vanishing))))) ≤
      finrank L L' * (Real.log |(discr L : ℝ)| + 2 * Real.log (c₀ + 1)) := by
  obtain ⟨θ, rfl, hθ⟩ := hint
  set c : L := Polynomial.aeval (θ : L) (Polynomial.derivative (minpoly ℚ (θ : L)))
  have hc0 : c ≠ 0 := aeval_derivative_minpoly_ne_zero _
  have lie_103 : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc0
  have h_loc_3154 : Algebra.norm ℚ (algebraMap L L' c) = Algebra.norm ℚ c ^ finrank L L' := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [h_loc_3154, rational_local_height_pow hS lie_103]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h_loc_1540 : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have h_loc_20338 : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let h_loc_21647 := IntermediateField.adjoin.powerBasis h_loc_1540
  let pb : PowerBasis ℚ L :=
    h_loc_21647.map ((IntermediateField.equivOfEq h_loc_3150).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by
    simp [pb, h_loc_21647, IntermediateField.adjoin.powerBasis_gen]
  have h_loc_8018 : pb.dim = finrank ℚ L := pb.finrank.symm
  have h_loc_4095 : (minpoly ℤ θ).natDegree = pb.dim := by
    have hfin := IntermediateField.adjoin.finrank h_loc_1540
    rw [h_loc_3150, IntermediateField.finrank_top'] at hfin
    rw [h_loc_8018, hfin, show (θ : L) = algebraMap (𝓞 L) L θ from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L h_loc_20338]
    exact ((minpoly.monic h_loc_20338).natDegree_map _).symm
  have hrank : finrank ℤ (𝓞 L) = pb.dim := by rw [RingOfIntegers.rank, h_loc_8018]
  let B : Basis (Fin pb.dim) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) hrank
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule
  let bN : Basis (Fin pb.dim) ℤ N :=
    ((Algebra.adjoin.powerBasis' h_loc_20338).basis.map
      (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr h_loc_4095)
  have hb := Submodule.natAbs_det_basis_change B N bN
  have hcoe : ((↑) ∘ bN : Fin pb.dim → 𝓞 L) = fun j : Fin pb.dim => θ ^ (j : ℕ) := by
    funext j
    simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
      PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
    change ((⟨θ, _⟩ : Algebra.adjoin ℤ {θ}) ^ ((finCongr h_loc_4095).symm j : ℕ) : 𝓞 L) = _
    simp
  rw [hcoe] at hb
  have hidx : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index =
      (B.det fun j : Fin pb.dim => θ ^ (j : ℕ)).natAbs := by
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]
  set P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix fun j => θ ^ (j : ℕ)
  have h_loc_23027 : B.det (fun j : Fin pb.dim => θ ^ (j : ℕ)) = P.det := Basis.det_apply _ _
  let h_loc_16592 : Basis (Fin pb.dim) ℚ L := B.localizationLocalization ℚ (nonZeroDivisors ℤ) L
  have h_loc_22689 : ∀ i, h_loc_16592 i = ((B i : 𝓞 L) : L) := fun i => by
    simp [h_loc_16592, Basis.localizationLocalization_apply]
  have weierstrass_root_parameters : (pb.basis : Fin pb.dim → L) =
      Matrix.vecMul h_loc_16592 ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext j
    rw [PowerBasis.coe_basis, hgen]
    have h := congrArg (fun z : 𝓞 L => (z : L)) (B.sum_toMatrix_smul_self
      (fun j : Fin pb.dim => θ ^ (j : ℕ)) j)
    change (θ : L) ^ (j : ℕ) = _
    rw [show (θ : L) ^ (j : ℕ) = ((θ ^ (j : ℕ) : 𝓞 L) : L) by push_cast; rfl, ← h]
    simp only [Matrix.vecMul, dotProduct, h_loc_22689, P, Matrix.map_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.coe_castRingHom, map_intCast, mul_comm]
  have h_loc_1624 : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (discr L : ℚ) := by
    rw [weierstrass_root_parameters, Algebra.discr_of_matrix_vecMul,
      show (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) from
        ((Int.castRingHom ℚ).map_det P).symm,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L B, discr_eq_discr]
    rfl
  have ten_101 := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := L) pb
  rw [hgen, h_loc_1624] at ten_101
  set k := finrank ℚ L * (finrank ℚ L - 1) / 2
  have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnorm : Algebra.norm ℚ c = (-1) ^ k * ((P.det : ℚ) ^ 2 * (discr L : ℚ)) := by
    rw [ten_101, ← mul_assoc, hsq, one_mul]
  have hD0 : (discr L : ℚ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have h_loc_2247 : (P.det : ℚ) ≠ 0 := by
    intro h
    apply lie_103
    rw [hnorm, h]
    ring
  have h_loc_25190 : rational_local_height S ((-1) ^ k) = 0 := by
    rw [rational_local_height_pow hS (by norm_num), rational_local_height_neg_one, mul_zero]
  rw [hnorm, local_height_mul hS (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h_loc_2247) hD0),
    h_loc_25190, zero_add, local_height_mul hS (pow_ne_zero _ h_loc_2247) hD0, rational_local_height_pow hS h_loc_2247]
  have h_ne_zero_1139 : P.det ≠ 0 := by exact_mod_cast h_loc_2247
  have h_lt_733 : 0 < (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index := by
    rw [hidx, h_loc_23027]
    exact Int.natAbs_pos.mpr h_ne_zero_1139
  have hI : rational_local_height S (P.det : ℚ) ≤ Real.log (c₀ + 1) := by
    have e : ((P.det.natAbs : ℤ) : ℚ) =
        (((Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) : ℚ) := by
      rw [hidx, h_loc_23027]
    rw [rational_local_height_nat_abs, e]
    refine rational_local_height_le hS (by exact_mod_cast h_lt_733) fun q hq => ?_
    rw [padicValInt.of_nat]
    exact hθ q hq
  have h_loc_19869 := rational_local_height_le_log_abs hS (discr_ne_zero L)
  push_cast at hI h_loc_19869 ⊢
  linarith

lemma exp_le_norm_prod_sub {C : ℝ} (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, Real.exp (-C) ≤ ‖z - a‖) :
    Real.exp (-(Multiset.card s : ℝ) * C) ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : Real.exp (-((Multiset.card s + 1 : ℕ) : ℝ) * C) =
        Real.exp (-C) * Real.exp (-(Multiset.card s : ℝ) * C) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)

omit [NumberField L'] in
lemma log_place_lower_bound {C : ℝ} (hC : 0 ≤ C) {exists_rational_intertwiner_of_weight_vanishing : L}
    (h_loc_3150 : IntermediateField.adjoin ℚ {exists_rational_intertwiner_of_weight_vanishing} = ⊤)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ exists_rational_intertwiner_of_weight_vanishing - ψ exists_rational_intertwiner_of_weight_vanishing‖) (v : InfinitePlace L') :
    -(finrank ℚ L : ℝ) * C ≤
      Real.log
        (v (algebraMap L L' (Polynomial.aeval exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ exists_rational_intertwiner_of_weight_vanishing))))) := by
  classical
  have hint : IsIntegral ℚ exists_rational_intertwiner_of_weight_vanishing := Algebra.IsIntegral.isIntegral exists_rational_intertwiner_of_weight_vanishing
  set P := minpoly ℚ exists_rational_intertwiner_of_weight_vanishing with hP
  set ψ : L →+* ℂ := v.embedding.comp (algebraMap L L')
  have hcomm : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ exists_rational_intertwiner_of_weight_vanishing) p = ψ (Polynomial.aeval exists_rational_intertwiner_of_weight_vanishing p) := by
    intro p
    simpa using Polynomial.aeval_algHom_apply ψ.toRatAlgHom exists_rational_intertwiner_of_weight_vanishing p
  have wed_100 : v (algebraMap L L' (Polynomial.aeval exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative P))) =
      ‖Polynomial.eval (ψ exists_rational_intertwiner_of_weight_vanishing) (Polynomial.derivative (P.map (algebraMap ℚ ℂ)))‖ := by
    rw [← InfinitePlace.norm_embedding_eq, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap, hcomm]
    rfl
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmonic : (P.map (algebraMap ℚ ℂ)).Monic := (minpoly.monic hint).map _
  have eva_108 : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have scaled_root_bound : ψ exists_rational_intertwiner_of_weight_vanishing ∈ (P.map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots eva_108, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hcomm,
      hP, minpoly.aeval, map_zero]
  have h_loc_15752 : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ exists_rational_intertwiner_of_weight_vanishing))
  rw [wed_100, hsplit.eval_root_derivative hmonic scaled_root_bound]
  have hfac : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots.erase (ψ exists_rational_intertwiner_of_weight_vanishing), Real.exp (-C) ≤ ‖ψ exists_rational_intertwiner_of_weight_vanishing - a‖ := by
    intro a ha
    rw [h_loc_15752.mem_erase_iff] at ha
    obtain ⟨hane, ball_subset_of_local_bounds⟩ := ha
    have h_loc_21108 : Polynomial.aeval a P = 0 := by
      rw [Polynomial.mem_roots eva_108, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ball_subset_of_local_bounds
      exact ball_subset_of_local_bounds
    let φ₀ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm
      ⟨a, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, h_loc_21108⟩⟩
    let ψ' : L →ₐ[ℚ] ℂ :=
      φ₀.comp ((IntermediateField.equivOfEq h_loc_3150).trans IntermediateField.topEquiv).symm.toAlgHom
    have hψ' : ψ' exists_rational_intertwiner_of_weight_vanishing = a := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
    have hneq : ψ ≠ (ψ' : L →+* ℂ) := by
      intro h
      apply hane
      rw [← hψ']
      exact (congrArg (fun f : L →+* ℂ => f exists_rational_intertwiner_of_weight_vanishing) h).symm
    have := hsep ψ (ψ' : L →+* ℂ) hneq
    simpa [hψ'] using this
  have hb := exp_le_norm_prod_sub (ψ exists_rational_intertwiner_of_weight_vanishing) _ hfac
  have hpos : 0 < ‖(((P.map (algebraMap ℚ ℂ)).roots.erase (ψ exists_rational_intertwiner_of_weight_vanishing)).map (ψ exists_rational_intertwiner_of_weight_vanishing - ·)).prod‖ :=
    lt_of_lt_of_le (Real.exp_pos _) hb
  rw [Real.le_log_iff_exp_le hpos]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hcard : Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ exists_rational_intertwiner_of_weight_vanishing)) ≤ finrank ℚ L :=
    (Multiset.card_erase_le).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_map _).le.trans (minpoly.natDegree_le exists_rational_intertwiner_of_weight_vanishing)))
  have : (Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ exists_rational_intertwiner_of_weight_vanishing)) : ℝ) ≤ finrank ℚ L := by
    exact_mod_cast hcard
  nlinarith

omit [NumberField L] [NumberField L'] in
lemma eval_scaled_coordinates (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.cone_coordinates s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.extend_coordinates t y) (𝒞.W f) := by
  classical
  set c := algebraMap L L' s
  set w : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt
  have hx : 𝒞.cone_coordinates s t y = fun v => c ^ w v * 𝒞.extend_coordinates t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.cone_coordinates, Cone.extend_coordinates, w, c, map_mul]
  rw [hx]
  conv_lhs => rw [(𝒞.W f).as_sum]
  conv_rhs => rw [(𝒞.W f).as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = 𝒞.k₁ := 𝒞.weighted_homogeneous_2 f (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial]
  have height_bound_prod : (m.prod fun i k => (c ^ w i * 𝒞.extend_coordinates t y i) ^ k) =
      c ^ 𝒞.k₁ * m.prod fun i k => 𝒞.extend_coordinates t y i ^ k := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [height_bound_prod]
  ring

lemma log_height_scaled_base_change {ι : Type} [Finite ι] {s : L} (hs : s ≠ 0) (t : ι → L) :
    logHeight (fun a => algebraMap L L' (s * t a)) = finrank L L' * logHeight t := by
  rw [← logHeight_smul_eq_logHeight t hs, ← w_arith.AnalyticHypotheses.log_height_base_change_1 (L' := L') (s • t)]
  rfl

end Field

end w_arith.AbelianHeights_1.IntegralHeights
