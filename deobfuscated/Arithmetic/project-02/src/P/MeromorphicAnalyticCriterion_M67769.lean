import P.ModelLiftingPrinciples_M45104

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (laurent_series_condition)
open ArithmeticProducts (alg_hom_eq_of_separable_pow laurent_subalgebra_condition QuadraticAlgebraPresentation homogeneous_system_of_integral_extension shift)

private lemma is_root_of_evaluation_relation {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : GaloisEquivariantPlaneData k d}
    (h : alg_hom_eq_of_separable_pow u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [alg_hom_eq_of_separable_pow, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [GaloisEquivariantPlaneData.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma fiber_injective_root_count {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : GaloisEquivariantPlaneData k d} {T : ℂ}
    (exists_bihomogeneous_coordinates : ArithmeticProducts.differential_field_condition) (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hu : QuadraticAlgebraPresentation φ f u)
    (hcard : k ≤ (homogeneous_system_of_integral_extension φ T).ncard) (hinj : InjOn (fun x => x f) (homogeneous_system_of_integral_extension φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := exists_bihomogeneous_coordinates A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation, -⟩ := (hF d u hu.2.2.1).2 T
  have eva_108 : u.F T ≠ 0 := h_monic_17.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (homogeneous_system_of_integral_extension φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots eva_108]
    have := is_root_of_evaluation_relation hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits eva_108 (IsAlgClosed.splits _)).mp hnd

private lemma aeval_projection_apply {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma ne_zero_of_eval_ne_zero {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem meromorphic_analytic_criterion : meromorphic_growth_condition_1 := by
  intro e extended_function_family hlo_133 hsep g n k d M a' hM hk hd
  obtain ⟨hC, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hM
  have matrix_comparison_of_local_data : 0 < k := by omega
  have nonvanishing_on_closed_ball_of_frequently := e.bounded_height_interpolation g ℂ M.toFixedPairDecomposition hC
  have hA : laurent_subalgebra_condition M.ring g := e.field_differential_condition.1 g M.toFixedPairDecomposition hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.toFixedPairDecomposition j b ∈ M.ring ∧ laurent_series_condition j (shift M.toFixedPairDecomposition j b) :=
    fun j b hj => (nonvanishing_on_closed_ball_of_frequently.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have mat_106 := e.points ℂ g M.toFixedPairDecomposition hC
  choose x hx using fun i => (mat_106.2 (M.val i) (exists_ad_nilpotent_eigenvector_of_row_pairings i)).1
  have com_102 : ∀ a (v : analytic_family_type k d n), analytic_family_extension_condition M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v wed_100 i
    rw [wed_100.2 i, hx, hx]
  have h_inj_137 : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(mat_106.2 _ (exists_ad_nilpotent_eigenvector_of_row_pairings i)).2.1 l, (mat_106.2 _ (exists_ad_nilpotent_eigenvector_of_row_pairings j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [aeval_projection_apply]; simp⟩
  have h_loc_18213 : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [aeval_projection_apply]; simp⟩
  have exists_mvpolynomial_of_bivariate : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => aeval_projection_apply Q p⟩
  obtain ⟨u, h_arg_3191, τ, -, -, -, hu⟩ := extended_function_family g n k d (Fin k → ℂ) S M.card_mul_error_le (fun _ => M) id (fun _ => a') matrix_comparison_of_local_data
    (by omega) hd (fun _ => ⟨⟨hC, exists_ad_nilpotent_eigenvector_of_row_pairings⟩, rfl⟩) (fun _ => hconst _) h_loc_18213 (fun _ => hconst _)
  let M₀ : CyclicInvariantDivisor ℂ g 0 := ⟨M.toFixedPairDecomposition, Fin.elim0⟩
  obtain ⟨u₀, measure_parameter, h_arg_5252, -, -, -, h_mem_1062⟩ := extended_function_family g 0 k d (Fin k → ℂ) S M.card_mul_error_le (fun _ => M₀) id (fun _ => a') matrix_comparison_of_local_data
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) h_loc_18213 (fun _ => hconst _)
  choose h_arg_2779 h_mem_426 using fun i => exists_mvpolynomial_of_bivariate _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := exists_mvpolynomial_of_bivariate _ measure_parameter.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ wed_100 => ?_⟩
    have hN := (e.intermediate_field_differential_condition_2 M.ring g k d (φ a) f v.1 hA matrix_comparison_of_local_data (wed_100.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, h_loc_19016⟩ := e.differential_condition_1 g k M.toFixedPairDecomposition hC hic hk
  obtain ⟨a₁, ha₁⟩ := (nonvanishing_on_closed_ball_of_frequently.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have h_le_3767 : Θ ≠ 0 := by
    apply ne_zero_of_eval_ne_zero (p := a₁)
    rw [← hΘ]
    apply (h_mem_1062 a₁).2.1.2
    have wed_100 := ((h_mem_1062 a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.intermediate_field_differential_condition_2 M.ring g k d φ₁ f (u₀ a₁).1 hA matrix_comparison_of_local_data (wed_100.1 φ₁ f ha₁ rfl)).2.2 hic h_loc_19016,
      fun i => i.elim0, fun i => i.elim0⟩
  have hlo_168 : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.Num_100 := by
    intro a h
    have wed_100 := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((h_mem_1062 a).1 _).1 ⟨wed_100.1, fun i => i.elim0⟩
    have h1 := (h_mem_1062 a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have h_ne_zero_151 : ∀ i, h_arg_2779 i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := hlo_133 g k M.toFixedPairDecomposition (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (nonvanishing_on_closed_ball_of_frequently.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply ne_zero_of_eval_ne_zero (p := a₂)
    rw [← h_mem_426]
    apply ((hu a₂).2.2 i).2.2
    have wed_100 := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [com_102 a₂ _ wed_100 i, ← hφ]
    exact fiber_injective_root_count e.finite_coordinate_condition_8 hA matrix_comparison_of_local_data (wed_100.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.field_differential_condition.2 M.ring g hA).2.2.2
  obtain ⟨Qs, h_ne_zero_758, hQs⟩ := (hsep g k M.toFixedPairDecomposition hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, h_arg_2779 i,
    mul_ne_zero (mul_ne_zero h_le_3767 h_ne_zero_758) (Finset.prod_ne_zero_iff.2 fun i _ => h_ne_zero_151 i), ?_⟩
  intro a v hQ wed_100
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨h_arg_12993, h_lt_508⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 wed_100
  have hN := (e.intermediate_field_differential_condition_2 M.ring g k d (φ a) f (u a).1 hA matrix_comparison_of_local_data (wed_100.1 (φ a) f rfl rfl)).1
  have h_loc_21164 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [h_mem_426]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [com_102 a _ wed_100] at hij
    exact h_inj_137 hinj (hQs a (φ a) h_lt_508 rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => h_loc_21164, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨hlo_168 a h_arg_12993, fun i => ⟨mem_univ _, h_loc_21164 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [wed_100.2 i, wed_100.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
