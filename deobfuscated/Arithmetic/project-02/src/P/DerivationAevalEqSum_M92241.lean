import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.Cone_M02834

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valuation_of_integral_element

theorem derivation_aeval_eq_sum {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem differential_generic_point_of_map (Q : System) {A B : Type} [Field A] [Field B] (g : A →+* B)
    (x : Fin Q.N → A) (h : Q.DifferentialGenericPoint (g ∘ x)) : Q.DifferentialGenericPoint x := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ?_, l, fun h0 => h2 ?_⟩
  · have h3 := h1 i
    rw [← derivation_aeval_eq_sum] at h3
    exact (map_eq_zero g).mp h3
  · rw [← derivation_aeval_eq_sum, h0, map_zero]

theorem eval_sum_base_change_derivations {K : Type} [Field K] [CharZero K] {m : ℕ} (g : Fin m → K)
    (D : Fin m → Derivation ℚ K K) (z : K) : (∑ i, g i • D i) z = ∑ i, g i * D i z := by
  simp

theorem derivations_of_transcendence_basis {K : Type} [Field K] [CharZero K] {m : ℕ} (hDE : FieldExtensionData.absolute_value_valuation_condition_1)
    (T : Fin m → K) (hT : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T)
    (D : Fin m → Derivation ℚ K K) (c : Fin m → K) (hc : ∀ i, c i ≠ 0)
    (hD : ∀ i j, D i (T j) = if i = j then c i else 0) :
    ∃ b : Basis (Fin m) K (Derivation ℚ K K), ⇑b = D := by
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simp only [eval_sum_base_change_derivations, hD, Derivation.coe_zero, Pi.zero_apply] at h1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hc i)
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, (d (T i) / c i) • D i := by
      have h := hDE K ⊥ K (Fin m) T hT (d - ∑ i, (d (T i) / c i) • D i) (fun z hz => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
        exact Derivation.map_algebraMap _ q) (fun j => by
        rw [Derivation.coe_sub, Pi.sub_apply, eval_sum_base_change_derivations]
        simp only [hD, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [div_mul_cancel₀ _ (hc j), sub_self])
      exact sub_eq_zero.mp h
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli commuting_matrix_polynomial_relation, Basis.coe_mk hli commuting_matrix_polynomial_relation⟩

end valuation_of_integral_element

theorem valuation_of_integral_element : cone_valuation_bound_of_polynomial_system := by
  intro h_loc_1639 hDE special_linear Q n c j k X R x hL hF hS
  obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_18939, hc, ⟨p₀, h_arg_614, hx₀⟩, hτ⟩ := hS
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hW : 0 < Q.W := hL.weights.1
  obtain ⟨h_arg_1115, h_loc_10050, h_arg_4078⟩ := special_linear Q X.K R.Ω (algebraMap X.K R.Ω) x R.u hL exists_ad_nilpotent_eigenvector_of_row_pairings hu0
  obtain ⟨h_arg_4985, h_arg_6293, -⟩ := h_arg_4078 h_loc_18939
  obtain ⟨y, h_loc_14963⟩ : ∃ y, Q.con_100 R x = y := ⟨_, rfl⟩
  have e : Q.eval_weighted_homogeneous_scale R.u (algebraMap X.K R.Ω ∘ x) = y := h_loc_14963
  rw [e] at h_arg_1115 h_loc_10050 h_arg_4985 h_arg_6293
  rw [h_loc_14963]
  set K : IntermediateField ℚ R.Ω := gen y with hK
  have hmem : ∀ p, y p ∈ K := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have h_mem_2131 : ∀ p, Q.pow y p ∈ K := by
    intro p
    unfold System.pow
    split_ifs
    · exact pow_mem (hmem p) _
    · exact zero_mem _
  have h_loc_19972 : Q.pow x p₀ = 1 := by
    simp [System.pow, h_arg_614, hx₀]
  have adj_101 : Q.pow y p₀ = R.u ^ Q.W := by rw [h_loc_10050 p₀, h_loc_19972, map_one, mul_one]
  have h_loc_18684 : R.u ^ Q.W ∈ K := adj_101 ▸ h_mem_2131 p₀
  have h_mem_835 : ∀ q : X.K, (∃ p, Q.pow x p = q) → algebraMap X.K R.Ω q ∈ K := by
    rintro q ⟨p, rfl⟩
    have h : algebraMap X.K R.Ω (Q.pow x p) = Q.pow y p / R.u ^ Q.W := by
      rw [h_loc_10050 p]
      field_simp
    rw [h]
    exact div_mem (h_mem_2131 p) h_loc_18684
  obtain ⟨x', hx'⟩ : ∃ x' : Fin Q.N → K, ∀ p, (x' p : R.Ω) = y p :=
    ⟨fun p => ⟨y p, hmem p⟩, fun _ => rfl⟩
  have h_loc_9919 : (algebraMap K R.Ω ∘ x') = y := funext hx'
  obtain ⟨T, h_arg_653, hTs⟩ : ∃ T : Fin (n + 1) → K, (T 0 : R.Ω) = R.u ^ Q.W ∧
      ∀ l, (T l.succ : R.Ω) = algebraMap X.K R.Ω (X.τ l) :=
    ⟨Fin.cons ⟨_, h_loc_18684⟩ (fun l => ⟨_, h_mem_835 _ (hτ l)⟩), rfl, fun _ => rfl⟩
  have hi1 : AlgebraicIndependent X.K (fun _ : Unit => R.u ^ Q.W) :=
    algebraicIndependent_unique_type_iff.mpr (R.free.pow hW)
  have norm_inv_two_mul_i_le_one := X.basis.1.sumElim_comp hi1
  let ε : Fin (n + 1) → Unit ⊕ Fin n := Fin.cons (Sum.inl ()) Sum.inr
  have hε : Function.Injective ε := by
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all [ε]
  have h_loc_22049 : AlgebraicIndependent ℚ T := by
    apply AlgebraicIndependent.of_comp (IntermediateField.val K)
    have h3 := norm_inv_two_mul_i_le_one.comp ε hε
    convert h3 using 1
    funext a
    cases a using Fin.cases
    · simp [ε, h_arg_653]
    · simp [ε, hTs]
  have halg : ∀ (z : K) (q : X.K), (z : R.Ω) = algebraMap X.K R.Ω q →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z q h_loc_22856
    by_contra trace_bound_of_entry_bounds
    have h1 := (h_loc_22049.option_iff_transcendental z).mpr trace_bound_of_entry_bounds
    have h2 := h1.comp (Option.map Fin.succ) (Option.map_injective (Fin.succ_injective _))
    have h3 := h2.map' (f := IntermediateField.val K) Subtype.val_injective
    have h4 : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim q X.τ) := by
      apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ X.K R.Ω)
      convert h3 using 1
      funext o
      cases o <;> simp [h_loc_22856, hTs]
    exact ((X.basis.1.option_iff_transcendental q).mp h4) (X.basis.isAlgebraic.isAlgebraic q)
  have h_loc_4679 : ∀ p, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) (x' p) := by
    intro p
    obtain ⟨-, hneg, -, -⟩ := hL.point X.K x exists_ad_nilpotent_eigenvector_of_row_pairings
    by_cases hwp : 0 < Q.wt p
    · have hdvd := hL.weights.2.1 p hwp.ne'
      have hle : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) hdvd
      have hm : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      apply IsAlgebraic.of_pow hm
      have hq := h_mem_835 (Q.pow x p) ⟨p, rfl⟩
      have hsplit : x' p ^ (Q.W / (Q.wt p).toNat) = T 0 * ⟨_, hq⟩ := by
        apply Subtype.ext
        have h := h_loc_10050 p
        simp only [System.pow, hwp, ite_true] at h
        simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, hx', h_arg_653]
        rw [h]
        simp [System.pow, hwp]
      rw [hsplit]
      refine IsAlgebraic.mul ?_ (halg _ _ rfl)
      exact isAlgebraic_algebraMap (⟨T 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range T))
    · rcases hneg p (not_lt.mp hwp) with h0 | ⟨hw0, h1⟩
      · refine halg _ 0 ?_
        rw [hx', ← h_loc_14963]
        simp [System.con_100, System.eval_weighted_homogeneous_scale, h0]
      · refine halg _ 1 ?_
        rw [hx', ← h_loc_14963]
        simp [System.con_100, System.eval_weighted_homogeneous_scale, h1, hw0]
  have hgen : gen x' = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
  have h_mem_2000 : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have hle : gen x' ≤
        (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T)) K).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact IntermediateField.isAlgebraic_adjoin_iff.mpr (h_loc_4679 p)
    rw [hgen] at hle
    exact ⟨fun z => mem_algebraicClosure_iff.mp
      ((IntermediateField.mem_restrictScalars ℚ).mp (hle (IntermediateField.mem_top)))⟩
  have hT : IsTranscendenceBasis ℚ T := h_loc_22049.isTranscendenceBasis_iff_isAlgebraic.mpr h_mem_2000
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT
  obtain ⟨D, -, h_loc_16134⟩ := h_loc_1639 K ⊥ (Fin (n + 1)) T hT'
  have h_loc_22224 : ((Q.W : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have h_ne_zero_1101 : T 0 ≠ 0 := by
    intro h
    apply pow_ne_zero Q.W hu0
    rw [← h_arg_653, h, ZeroMemClass.coe_zero]
  let D' : Fin (n + 1) → Derivation ℚ K K :=
    Fin.cons (((Q.W : K) * T 0) • D 0) (fun i => D i.succ)
  let continuous_dbar_norm_sq_sum : Fin (n + 1) → K := Fin.cons ((Q.W : K) * T 0) (fun _ => 1)
  have h_ne_zero_817 : ∀ i, continuous_dbar_norm_sq_sum i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact mul_ne_zero h_loc_22224 h_ne_zero_1101
    · exact one_ne_zero
  have hD' : ∀ i l, D' i (T l) = if i = l then continuous_dbar_norm_sq_sum i else 0 := by
    intro i l
    cases i using Fin.cases
    · simp only [D', continuous_dbar_norm_sq_sum, Fin.cons_zero, Derivation.smul_apply, h_loc_16134, smul_eq_mul]
      split_ifs <;> simp
    · simp only [D', continuous_dbar_norm_sq_sum, Fin.cons_succ, h_loc_16134]
  obtain ⟨b, hb⟩ := valuation_of_integral_element.derivations_of_transcendence_basis hDE T hT' D' continuous_dbar_norm_sq_sum h_ne_zero_817 hD'
  have hrel : ∀ a (z : K), R.D a (z : R.Ω) = ((D' a z : K) : R.Ω) := by
    intro a
    have hbot : ∀ z ∈ (⊥ : IntermediateField ℚ K),
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) z = 0 := by
      intro z hz
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact Derivation.map_algebraMap _ q
    have h_loc_10579 : ∀ i,
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) (T i) = 0 := by
      intro i
      rw [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero, Derivation.compAlgebraMap_apply]
      change R.D a (algebraMap K R.Ω (T i)) = algebraMap K R.Ω (D' a (T i))
      rw [hD']
      simp only [IntermediateField.algebraMap_apply]
      cases a using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero =>
          rw [h_arg_653, Derivation.leibniz_pow, R.euler.1]
          simp [continuous_dbar_norm_sq_sum, h_arg_653, nsmul_eq_mul, smul_eq_mul, pow_sub_one_mul hW.ne']
        | succ l1 =>
          have eva_108 : (0 : Fin (n + 1)) ≠ l1.succ := (Fin.succ_ne_zero l1).symm
          rw [hTs, R.euler.2]
          simp [eva_108]
      | succ derivation_coordinate_eq_sum =>
        cases i using Fin.cases with
        | zero =>
          rw [h_arg_653, Derivation.leibniz_pow, (R.extend _).1]
          simp
        | succ l1 =>
          rw [hTs, (R.extend _).2, X.dual]
          by_cases hjl : derivation_coordinate_eq_sum = l1 <;> simp [continuous_dbar_norm_sq_sum, hjl]
    have h := hDE K ⊥ R.Ω (Fin (n + 1)) T hT' _ hbot h_loc_10579
    intro z
    have h2 := congrArg (fun d : Derivation ℚ K R.Ω => d z) h
    simpa [sub_eq_zero] using h2
  have hlv : ∀ v : Fin (n + 1) → K,
      algebraMap K R.Ω (derivation_height (⇑b) v) = derivation_height R.D (fun i => (v i : R.Ω)) := by
    intro v
    unfold derivation_height
    rw [RingHom.map_det, hb]
    congr 1
    ext a i
    simp [hrel]
  have h_loc_2526 : ∀ p, algebraMap K R.Ω (Q.pow x' p) = Q.pow y p := by
    intro p
    unfold System.pow
    split_ifs <;> simp [hx']
  have h_loc_12892 : Q.DifferentialGenericPoint x' :=
    valuation_of_integral_element.differential_generic_point_of_map Q (algebraMap K R.Ω) x' (by rw [h_loc_9919]; exact h_arg_1115)
  obtain ⟨f, eq_zero_of_rat_mul_integral, h_mem_1140⟩ := hF K R.Ω (n + 1) c j k x' b (Nat.succ_pos n) h_loc_12892 hgen
    (by rw [h_loc_9919]; exact h_arg_4985)
    (by rw [h_loc_9919, h_arg_6293]; exact (Set.encard_image_le _ _).trans hc)
  refine ⟨(f : R.Ω), f.2, (map_ne_zero (algebraMap K R.Ω)).mpr eq_zero_of_rat_mul_integral, fun O hO => ?_⟩
  obtain ⟨v, hunit, hineq⟩ := h_mem_1140 O hO
  refine ⟨fun i => (v i : R.Ω), fun i => (v i).2, fun hG => ?_, fun a ha B hB h_loc_19980 p => ?_⟩
  · rw [← h_loc_9919] at hG
    exact hunit hG
  · have h := hineq a (by rw [h_loc_9919]; exact ha) B hB (fun p => by rw [h_loc_2526 p]; exact h_loc_19980 p) p
    have e1 : algebraMap K R.Ω (Q.pow x' p ^ k * f) = Q.pow y p ^ k * (f : R.Ω) := by
      rw [map_mul, map_pow, h_loc_2526]
      rfl
    rw [e1, hlv, show n + 1 + 2 = n + 3 from rfl] at h
    exact h

end w_arith.PolynomialLinearAlgebra_1.Cone
