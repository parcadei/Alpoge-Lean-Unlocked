module
public import P.LieSubalgebraReduction_M77372
public import P.CotangentExtensionCriterion_M70510
public import P.TotalDegreePderivLeOfLeSucc_M62304
public import P.TotalDegreePderivLeOfLeSucc_M75301
public import P.MapMemSpanRange_M42101
public import P.AevalSmulOfIsHomogeneous_M01468

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.lie_reduction_finite_place_condition
open MvPolynomial

theorem span_membership_of_linear_constraints {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (h_loc_15940 : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', h_loc_24045, h_lt_96⟩ := intermediate_field_criterion_3.positive_degree_specialization (K := K) e
  refine (h_lt_96 t).1 fun i' => ?_
  let AffineLieMorphism : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let CyclotomicBaseField : (Fin g → E) →ₗ[E] E := ∑ a, h_loc_24045 i' a • LinearMap.proj a
  have exists_det_difference_representation : ⨅ i, LinearMap.ker (AffineLieMorphism i) ≤ LinearMap.ker CyclotomicBaseField := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [AffineLieMorphism] using hs i
    have hK := (h_lt_96 fun a => algebraMap E K (s a)).2 (intermediate_field_criterion_3.map_mem_span_range_3 (h_loc_15940 s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [CyclotomicBaseField] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker exists_det_difference_representation)
  have h_loc_16179 : ∀ a, h_loc_24045 i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [CyclotomicBaseField, AffineLieMorphism, Pi.single_apply] using this.symm
  simp_rw [h_loc_16179, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

theorem sum_smul_differential_values {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.value_1 a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [HomogeneousCoefficientSystem.value_1, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem projective_chart_map {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.projective_chart_condition_1 o x) : ω.projective_chart_condition_1 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [intermediate_field_condition_108.aeval_alg_hom_apply, h.2.2 i, map_zero]⟩

theorem value_map_of_derivation_compatibility {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.value_1 a o (fun l => f (x l)) D' = f (ω.value_1 a o x D) := by
  simp only [HomogeneousCoefficientSystem.value_1, h, intermediate_field_condition_108.aeval_alg_hom_apply, map_sum, map_mul]

def derivation_eval {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem derivation_eval_apply {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    derivation_eval x D = D x := rfl

theorem sum_smul_derivation_apply_1 {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← derivation_eval_apply, map_sum]
  rfl

theorem base_change_cotangent_relation {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.value_1 a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.value_1 a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, h_mem_1245⟩ := exists_specialization_with_inverses (E := E) β
  have is_unit_of_matrix_base_change : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    intermediate_field_condition_108.aeval_alg_hom_apply (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (sum_smul_differential_values lam o β D₀).symm.trans (h1 D₀)
  have := h_mem_1245 ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [sum_smul_differential_values]
  simpa [a, is_unit_of_matrix_base_change, map_sum] using this

theorem exists_kernel_relation {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_loc_15940 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (exists_det_difference_representation : ∀ D : Derivation E K₂ K₂, (∀ a, ω.value_1 a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (h_loc_8470 : ∀ j a, ω.value_1 a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.value_1 a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let shifted_index : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • derivation_eval (z' l)
  have h_loc_21753 : ∀ a D, shifted_index a D = ω.value_1 a o' z' D := fun a D => by
    simp [shifted_index, derivation_eval_apply, HomogeneousCoefficientSystem.value_1, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • shifted_index a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.value_1 a o' z' D := fun j D => by
    simp [θ, h_loc_21753, Algebra.smul_def]
  let AffineLieMorphism : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => derivation_eval (z' (σ s))
  have key : derivation_eval (z' l) ∈ Submodule.span K₂ (Set.range AffineLieMorphism) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have h_loc_24265 : ∀ j, ∑ a, lam j a • ω.value_1 a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (span_membership_of_linear_constraints e lam h_loc_15940 (fun a => ω.value_1 a o' z' D) h_loc_24265)
    have house_zero_2 : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := exists_det_difference_representation (D + ∑ j, α' j • D' j) fun a => by
        rw [← h_loc_21753 a, map_add, map_sum]
        simp only [map_smul]
        simp only [h_loc_21753, h_loc_8470, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, sum_smul_derivation_apply_1] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := house_zero_2 (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, derivation_eval_apply]
    have h := house_zero_2 l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have abv_100 := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, AffineLieMorphism,
    Sum.elim_inl, Sum.elim_inr, hθ, derivation_eval_apply, smul_eq_mul] at abv_100
  exact abv_100.symm

theorem exists_generic_evaluation (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws) (commuting_matrix_polynomial_relation : ω.IntegralSubsetMonomials)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_loc_15940 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.projective_chart_condition_1 o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value_1 a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value_1 a o β D = algebraMap E K (e j a))
    {h_loc_18639 : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.projective_chart_condition_1 h_loc_18639 ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.projective_chart_condition_1 o β₂ ∧ ω.projective_chart_condition_1 o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.value_1 a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.value_1 a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', ring_hom_ext_of_surjective_mod⟩ := cotangent_extension_criterion k E K₀ K
  choose IsRelativeDerivation_1 h_le_2821 using h2
  choose D' h_ne_zero_9 h_arg_6059 using fun j => ring_hom_ext_of_surjective_mod (IsRelativeDerivation_1 j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.projective_chart_condition_1 h_loc_18639 ζ₂ := projective_chart_map (i.restrictScalars k) hζ
  have h_loc_19997 : ω.projective_chart_condition_1 o β₂ := projective_chart_map (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.value_1 a o β₂ D = 0 := fun D j =>
    base_change_cotangent_relation i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.projective_chart_condition_1 o x → Interior_1 ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨h_loc_21767, h_loc_3635⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, h_loc_24806⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_loc_19997.2.2 (hint h_loc_19997)
  obtain ⟨j₀, l₀, eva_108⟩ := G.complete K₂ h_loc_21767 PB ζ₂ β₂ h_loc_3635 h_loc_24806
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub h_loc_21767 PB).BaseChangeCompatibility lv := G.sound K₂ h_loc_21767 PB ζ₂ β₂ h_loc_3635 h_loc_24806 j₀ l₀ eva_108
  obtain ⟨o', h_arg_7123, ho'⟩ := hsub.interior_of_base_change
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have h_loc_4423 : ((G.group K₂).sub h_loc_21767 PB).BaseChangeCompatibility z' := hsub.smul (inv_ne_zero ho')
  have h_loc_8812 : ω.projective_chart_condition_1 o' z' := ⟨h_arg_7123, by simp [z', ho'], h_loc_4423.polynomial_window_estimate hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.value_1 a o' z' D = ω.value_1 a h_loc_18639 ζ₂ D - ω.value_1 a o β₂ D :=
    fun D a => G.invariant K₂ h_loc_21767 PB ζ₂ β₂ z' h_loc_18639 o o' h_loc_3635 h_loc_24806 h_loc_4423 hζ₂ h_loc_19997 h_loc_8812 a (D.restrictScalars k)
  have h_loc_8470 : ∀ j a, ω.value_1 a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have wed_100 := value_map_of_derivation_compatibility (ω := ω) (i'.restrictScalars k) a o β (IsRelativeDerivation_1 j) (D' j) (fun l => h_arg_6059 j (β l))
    rw [h_le_2821] at wed_100
    rw [hinv, show ω.value_1 a o β₂ (D' j) = _ from wed_100.trans (i'.commutes _)]
    simp [HomogeneousCoefficientSystem.value_1, ζ₂, h_ne_zero_9]
  let InvolutionPreservingRepresentation : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, h_le_3620, hδ, h_arg_11190⟩ :=
    IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range (Matrix.vecMulLinear InvolutionPreservingRepresentation))
  choose α hα using fun s => LinearMap.mem_range.1 (h_le_3620 s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have h_loc_14731 : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, sum_smul_derivation_apply_1]
    rfl
  have h_loc_4943 : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', sum_smul_derivation_apply_1, h_ne_zero_9]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    independence_of_dual_derivations i _ D'' h_loc_4943 fun s s' => by rw [h_loc_14731]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := h_arg_11190 (Matrix.vecMulLinear InvolutionPreservingRepresentation α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear InvolutionPreservingRepresentation α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using exists_kernel_relation e lam h_loc_15940 o' z' σ D'
    (fun D h l => commuting_matrix_polynomial_relation K₂ o' z' h_loc_8812 (D.restrictScalars k) h l) h_loc_8470 hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, h_loc_19997, h_loc_8812, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end Corollaries_1.LogCotangent_1.lie_reduction_finite_place_condition
