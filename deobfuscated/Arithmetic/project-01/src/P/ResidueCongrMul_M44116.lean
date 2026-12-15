module
public import P.NonzeroCoeffVanishingCriterion_M13269
public import P.ExistsNonzeroMaximalMinor_M48273

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix
open Fintype (card)

namespace support_cardinality_bound_1

section Values
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, h]

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z (add_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem place_val_linear_combination {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [place_val_zero]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, has_value_at_add z (h i) (sum_mem fun j _ => h j), ih]

theorem specialize_mv_polynomial {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [val_eq_hom_of_mem z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, has_value_at_add z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, residue_congr_mul z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩

end Values

theorem derivation_aeval_option {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl

theorem smooth_presentation_descent (𝒢 : Germ ℚ) (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad d]
  simp

theorem independent_derivation_frame (𝒢 : Germ ℚ) (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let hecke_transform : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis hecke_transform
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis hecke_transform, Fintype.card_fin, hcard])

end support_cardinality_bound_1

open support_cardinality_bound_1 in
theorem support_cardinality_bound : support_cardinality_bound_1 := by
  intro h_loc_1609 _ hlo_138 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB wed_100 height_bihomogeneous_le
  have h_loc_8440 := h_loc_1609 ℚ 𝒢 a X L
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := h_loc_8440.2.2.1
  have h_linIndep_68 : LinearIndependent 𝒢.K 𝒢.D := (h_loc_8440.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (h_loc_8440.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.exists_complementary_rank_minor u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card height_bihomogeneous_le]
  obtain ⟨I, hI⟩ := CutOutInWeight_1.independence_bound_2.bounded_minor_factorization.exists_nonzero_maximal_minor _ hrank
  have hInj := CutOutInWeight_1.independence_bound_2.bounded_minor_factorization.injective_of_det_ne_zero _ I hI
  have dif_105 : (Matrix.of fun b c => 𝒢.exists_complementary_rank_minor u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.exists_complementary_rank_minor u f b (I c)) = ((𝒢.exists_complementary_rank_minor u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let tensor_action_measure_and_linearity : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let extended_lie_algebra : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have h_loc_7959 : extended_lie_algebra.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype tensor_action_measure_and_linearity.det = extended_lie_algebra.det := by rw [RingHom.map_det]; rfl
    have h2 : tensor_action_measure_and_linearity.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply dif_105
    have h3 : 𝒢.z.φ tensor_action_measure_and_linearity.det = (Matrix.of fun b c => 𝒢.exists_complementary_rank_minor u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [tensor_action_measure_and_linearity, Germ.exists_complementary_rank_minor, val_eq_hom_of_mem _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (hlo_138 ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : extended_lie_algebra *ᵥ g = 0 := by
      funext b
      calc (extended_lie_algebra *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← smooth_presentation_descent 𝒢 parabolic_lie_automorphism_exp_of_nilpotent_ad (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero h_loc_7959 hMg)
  have h_loc_5765 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := independent_derivation_frame 𝒢 parabolic_lie_automorphism_exp_of_nilpotent_ad h_linIndep_68 (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero h_loc_7959 (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => wed_100 k (I c)]
      rfl)
    rw [happ _ fun k => wed_100 k l]
    simp [congrFun hw0]
  choose P hP using fun l => (hlo_138 ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => h_loc_5765 d hd l
  refine ⟨I, P, hInj, dif_105, hAI, fun l => ?_⟩
  obtain ⟨Y, h_loc_21456⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have h_loc_13118 : Y none = f l := by rw [h_loc_21456]; rfl
  have h_mem_1290 : ∀ c, Y (some c) = f (I c) := fun c => by rw [h_loc_21456]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [h_loc_13118]; exact (hU.2 l).1.1
    | some c => rw [h_mem_1290]; exact (hU.2 (I c)).1.1
  have h_loc_2056 : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [h_loc_21456]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← h_loc_21456] at h0
  rw [h_loc_2056]
  refine ⟨hS, ?_, by rw [h_loc_21456]; exact hd, fun b => ?_⟩
  · rw [← (specialize_mv_polynomial 𝒢.z Y hY (P l)).2, h0, place_val_zero]
  · have hc := derivation_aeval_option (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, h_loc_13118] at hc
    simp only [h_mem_1290] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (specialize_mv_polynomial 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [place_val_zero, has_value_at_add _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      residue_congr_mul _ (hm _) (hmem b l), place_val_linear_combination _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [residue_congr_mul _ (hm _) (hmem _ _), (specialize_mv_polynomial 𝒢.z Y hY _).2] at hv'
    exact hv'.symm

end w_arith.V.number_field_polynomial_2
