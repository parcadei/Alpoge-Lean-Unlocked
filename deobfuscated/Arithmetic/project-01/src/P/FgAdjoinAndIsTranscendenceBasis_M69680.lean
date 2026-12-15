import Mathlib
import P.AdjointGeneratingTriple_M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

section Closure

variable {E : Type}

private def IsSubringPredicate (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem IsSubringPredicate.fg_adjoin_and_is_transcendence_basis {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem IsSubringPredicate.pol_100 {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem IsSubringPredicate.witt_filtration_finset_prod {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem IsSubringPredicate.det {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.pol_100 Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.witt_filtration_finset_prod Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem IsSubringPredicate.uniform_basis_bound_adjugate {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem IsSubringPredicate.bounded_adjoint_lattice_of_block_action {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (wed_100 : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.pol_100 Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (wed_100 j)

private theorem linear_apply_matrix_eq_sum {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem IsSubringPredicate.exists_taylor_dominance {Q : (E → ℂ) → Prop} (hQ : IsSubringPredicate Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have h_loc_24996 : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => linear_apply_matrix_eq_sum P (A w) l
  rw [h_loc_24996]
  exact hQ.pol_100 Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.pol_100 Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem is_subring_analytic_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : IsSubringPredicate fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem is_subring_analytic_on_nhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : IsSubringPredicate fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem is_subring_analytic_on_domain (n0 : is_compatible_lie_extension) {d : Type} (D : Set (d → ℂ)) :
    IsSubringPredicate fun f : (d → ℂ) → ℂ => analytic_on_domain D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show has_polynomial_relation_on D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem exists_simultaneously_independent_family {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ mem_subfield_of_algebraic_sequence ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v mem_subfield_of_algebraic_sequence k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨mem_subfield_of_algebraic_sequence, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem mem_span_of_maximal_independent {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have h_mem_1598 : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at h_mem_1598
  have hle := hmax (insert i K) h_mem_1598
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem analytic_polynomial_map_property : analytic_map_condition_6 := by
  intro _ n0 n1 d n _ _ ω a Δ D h_exists_154 h_arg_13076 h_arg_12532
  classical
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, K, h_arg_4222, h_arg_8348⟩ :=
    exists_simultaneously_independent_family (fun u j => ω j (a u)) Δ h_exists_154.ne
  have h_mem_2408 : a mem_subfield_of_algebraic_sequence ∈ D := h_exists_154.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a mem_subfield_of_algebraic_sequence))
  have exists_det_difference_representation : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 h_arg_4222 c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective exists_det_difference_representation
  have h_loc_19624 : ∀ k : K, P (ω k (a mem_subfield_of_algebraic_sequence)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a mem_subfield_of_algebraic_sequence) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a mem_subfield_of_algebraic_sequence) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, h_loc_19624, Pi.single_apply, Matrix.one_apply]
  have h_loc_1950 : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w dif_105
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h_loc_10337 : M w *ᵥ c = 0 := by rw [← h_loc_1950, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero dif_105 h_loc_10337)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, IsSubringPredicate Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ h_loc_576
    have h_loc_4763 : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.exists_taylor_dominance P (ω k) (h_loc_576 k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.bounded_adjoint_lattice_of_block_action _ _ (hQ.uniform_basis_bound_adjugate M h_loc_4763) (fun l => hQ.exists_taylor_dominance P (ω i) (h_loc_576 i) l) k
    refine ⟨hQ.det M h_loc_4763, hadj, fun i p q => ?_⟩
    have h_loc_24996 : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [h_loc_24996]
    exact hQ.fg_adjoin_and_is_transcendence_basis (hQ.2.2 _ _ (hQ.det M h_loc_4763) (h_loc_576 i p q))
      (hQ.pol_100 Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (h_loc_576 k p q))
  have h_loc_14065 := closed _ (is_subring_analytic_at (a mem_subfield_of_algebraic_sequence)) fun j p q => h_arg_13076 j p q (a mem_subfield_of_algebraic_sequence) h_mem_2408
  have h_mem_1067 := closed _ (is_subring_analytic_on_nhd D) fun j p q => h_arg_13076 j p q
  have h_loc_3891 := closed _ (is_subring_analytic_on_domain n0 D) fun j p q => h_arg_12532 j p q
  have h_loc_2247 : (M (a mem_subfield_of_algebraic_sequence)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have h_ne_zero_20 : ∀ᶠ w in 𝓝 (a mem_subfield_of_algebraic_sequence), (M w).det ≠ 0 := h_loc_14065.1.continuousAt.eventually_ne h_loc_2247
  have h_mem_1624 : ∀ i p q, ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, u ∈ Δ := h_exists_154.isOpen.mem_nhds hu2
    have h_ne_zero_70 : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, (M (a u)).det ≠ 0 :=
      (h_exists_154.ana_103 mem_subfield_of_algebraic_sequence hu2).continuousAt.tendsto.eventually h_ne_zero_20
    filter_upwards [hΔ, h_ne_zero_70] with u hu dif_105
    refine ⟨h_exists_154.maps hu, ?_⟩
    have hlo_136 := mem_span_of_maximal_independent (fun j => ω j (a u)) K (hindep _ dif_105)
      (fun K' hK' => h_arg_8348 u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hlo_136
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, h_loc_1950]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have house_zero_2 : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a mem_subfield_of_algebraic_sequence h_exists_154.is_open_1 h_exists_154.conv.isPreconnected (h_mem_1067.2.2 i p q)
      (h_loc_3891.2.2 i p q) (h_exists_154.ind mem_subfield_of_algebraic_sequence hu2) (h_mem_1624 i p q)
  refine ⟨mem_subfield_of_algebraic_sequence, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (h_loc_14065.1.inv h_loc_2247).mul (h_loc_14065.2.1 i k), ?_⟩
  filter_upwards [h_ne_zero_20, h_exists_154.is_open_1.mem_nhds h_mem_2408] with w dif_105 h_mem_1693
  refine ⟨hindep w dif_105, fun i => ?_⟩
  ext p q
  have h := house_zero_2 i p q w h_mem_1693
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ dif_105]
  linear_combination -h

end SiegelGeometry.holds_for_admissible_forms
