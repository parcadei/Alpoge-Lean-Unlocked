import P.ReindexMul_M78471

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

theorem prime_power_criterion : prime_power_condition_4 := by
  intro p _ _ m A _ _ Z int_109
  have names : PrimeLocalAnalysis.siegel_uniformization_1 fun ω k =>
      exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m) ω :=
    PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_torsion_orbit_sum (Function.Embedding.refl ℕ) (1 : fib_100 p m) (split_two_indices A)
  obtain ⟨g, hg⟩ := PrimeLocalAnalysis.conj' names.1 int_109.1
      (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent names int_109)
  have ex : ∃ g : configuration_permutation_subgroup, ∀ k, prime_power_lift_condition_reindex g (exists_valuation_comparison_family (Function.Embedding.refl ℕ)
      (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold equivariant_action_of_compatibility
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (finitary_linear_group siegel_uniformization_1 characteristic_locus fib_100 lie_preservation_equations weighted_polynomial_submodule_of_lattice_pairs)

namespace lie_equation_linear_combination

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def vector_covector_operator (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem vector_covector_operator_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    vector_covector_operator a f x = x + ∑ k, f k x • a k := by
  simp [vector_covector_operator]

theorem vector_covector_operator_add {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : vector_covector_operator a f (vector_covector_operator b f x) = vector_covector_operator (a + b) f x := by
  simp only [vector_covector_operator_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem vector_covector_operator_zero (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : vector_covector_operator 0 f x = x := by
  simp [vector_covector_operator_apply]

def finite_polynomial_system_estimate (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (vector_covector_operator a f) (vector_covector_operator (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, vector_covector_operator_add (fun j k => by simp [h]), add_neg_cancel,
          vector_covector_operator_zero]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, vector_covector_operator_add h, neg_add_cancel, vector_covector_operator_zero]; rfl)

def finitary_transvection (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : finitary_linear_group R :=
  ⟨finite_polynomial_system_estimate a f h, hf.mono fun n hn => by simp [finite_polynomial_system_estimate, vector_covector_operator_apply, hn]⟩

theorem finsupp_transform_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (finitary_transvection a f h hf).1 x = x + ∑ k, f k x • a k :=
  vector_covector_operator_apply a f x

theorem operator_preserves_first_coordinate (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (finitary_transvection a f h hf).1 x 0 = x 0 := by
  rw [finsupp_transform_apply]
  simp [ha]

theorem finsupp_dual_coordinate_relation [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (height_cons_one_le_sum : ∀ k, v k 0 = 0)
    (h_ne_zero_999 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_loc_9247 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : finitary_linear_group R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_loc_9247]
  let E₁ := finitary_transvection v f h1 hf1
  let E₂ := finitary_transvection (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, operator_preserves_first_coordinate _ _ _ _ (fun k => by simp [hc0 k]),
      operator_preserves_first_coordinate _ _ _ _ height_cons_one_le_sum]
  · rw [hmul, finsupp_transform_apply, finsupp_transform_apply]
    simp [f, h_ne_zero_999, hc0]
  · rw [hmul, finsupp_transform_apply, finsupp_transform_apply]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_loc_9247, hd]

theorem surjective_of_siegel_uniformization {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra eva_108
  push Not at eva_108
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => eva_108 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [Ari_102.PrimeLocalAnalysis.thi_100, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem split_index_bounds (A : Type) [Fintype A] (k : A) : 0 < split_two_indices A k ∧ split_two_indices A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem mem_unit_hyperplane_iff {p m : ℕ} (x : weighted_polynomial_submodule_of_lattice_pairs p m) : x ∈ Ari_102.Pri_101.hyp (1 : fib_100 p m) 0 ↔ x 0 = 0 := by
  have : Ari_102.Pri_101.hyp (1 : fib_100 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hlo_200 => hl (hlo_200 ▸ h0)⟩

end lie_equation_linear_combination

theorem prime_residue_condition_holds_8 : lie_equation_linear_combination := by
  intro p _ m A A' _ _ _ _ Z L _ h_mem_505
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := lie_equation_linear_combination.surjective_of_siegel_uniformization h_mem_505 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => split_two_indices A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (split_two_indices A).injective (by simpa [c] using h)
  have hA := lie_equation_linear_combination.split_index_bounds A
  have hA' := lie_equation_linear_combination.split_index_bounds A'
  have h_loc_24499 : ∀ j k, split_two_indices A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have h_loc_4555 : ∀ β k, split_two_indices A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_loc_16074, hS⟩ := lie_equation_linear_combination.finsupp_dual_coordinate_relation (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (split_two_indices A k) 1) (fun j => Finsupp.lapply (split_two_indices A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [h_loc_24499 j k])
        (fun j k => by simp [Ne.symm (h_loc_24499 j k)])
    (fun j k => by simp [Finsupp.single_apply, (split_two_indices A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (split_two_indices A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (split_two_indices A' β)
  have wed_100 : ∀ k l, (∀ β, split_two_indices A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (split_two_indices A' β) := fun j x => by simp [ψ]
  have h_loc_21870 : ∀ k β, v k (split_two_indices A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (split_two_indices A').injective.eq_iff]
  have h_ne_zero_385 : ∀ β, split_two_indices A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, adj_101, h_loc_17865, hT⟩ := lie_equation_linear_combination.finsupp_dual_coordinate_relation v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => wed_100 k 0 h_ne_zero_385)
    (fun j => by simp [hψ, h_ne_zero_385])
    (fun j k => wed_100 j _ fun β => h_loc_4555 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (h_loc_4555 β k)])
    (fun j k => by
      rw [hψ]
      simp only [h_loc_21870, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ split_two_indices A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have h_le_6181 : ∀ k, S.1.symm (Finsupp.single (split_two_indices A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_loc_23816 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, adj_101, h_loc_23816]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_loc_16074.symm, h_loc_17865]
  · ext x
    simp only [Ari_102.Pri_101.aeval_preserves_congruence, Submodule.mem_map, lie_equation_linear_combination.mem_unit_hyperplane_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [h_le_6181, hT]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace modular_prime_condition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem cone_sum_compatibility {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.exists_finite_bihomogeneous_relations n E) x) (hx' : Cone (S.exists_finite_bihomogeneous_relations n E) x') (hy : Cone (S.exists_finite_bihomogeneous_relations n E') y)
    (hy' : Cone (S.exists_finite_bihomogeneous_relations n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  have sub := (S.cone_additive_and_bounded h₁).2
  have sub' := (S.cone_additive_and_bounded h₂).2
  exact (polar_cone_of_indep ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem homogeneous_circuit_transfer (hγ : InseparableResidueComparison p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b))
    (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ (S.exists_branched_fibers_and_pullback γ n a') (S.exists_branched_fibers_and_pullback γ n b')) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit κ (S.exists_branched_fibers_and_pullback γ n (a + a')) (S.exists_branched_fibers_and_pullback γ n (b + b')) := fun E E' hE => by
  have hle_121 := PrimeResidueMeasures.uniformization_shear_1 hE κ
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 hle_121).1
  have m := fun {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) => S.shifted_point_mem_ball hγ hE
  rw [S.pullback_preserves_addition hγ h₃, S.pullback_preserves_addition hγ h₁, S.pullback_preserves_addition hγ h₂,
      cone_sum_compatibility S hle_121 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    cone_sum_compatibility S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem shifted_character_comparison (hγ : InseparableResidueComparison p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, norm_kronecker_eq_mul a (k + i) ≤ norm_kronecker_eq_mul b k) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i * χ) (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b) := by
  have single : ∀ (j : Fin n) t E, siegel_uniformization_1 E →
      S.exists_branched_fibers_and_pullback γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.pullback_of_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine PrimeResidueMeasures.coordinate_pair_induction (ι := Unit) i
    (P := fun A B => PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i * χ) (S.exists_branched_fibers_and_pullback γ n fun k => A ((), k))
      (S.exists_branched_fibers_and_pullback γ n fun k => B ((), k)))
    (fun A B A' B' s s' => homogeneous_circuit_transfer S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.eq_zero_of_vanishes_on_real γ _).trans (S.eq_zero_of_vanishes_on_real γ _).symm)
  · have gen := (S.prime_power_mul_circuit hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.residue_sum_zero_index hγ hE]
    exact (S.eq_zero_of_vanishes_on_real γ E).trans (MetricCone.smul_zero_1 t).symm
  · exact ((S.prime_power_mul_circuit hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem fiber_character_sum_identity (hγ : InseparableResidueComparison p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E a = (S.exists_branched_fibers_and_pullback γ n (fun j => a (α, j)) (E α) ⊞₂ S.exists_branched_fibers_and_pullback γ n (fun j => a (β, j))
        (E β)) ⊞₂
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase α).erase β) fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_additive_pairing_cone_2 hE
  flat.sum_eq_pair_add_sum_erase (u := fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.shifted_point_mem_ball hγ ((joint_iff_marginals_and_independence.1 hE).1 δ) _)

end modular_prime_condition

theorem modular_prime_property : modular_prime_condition := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := residue_comparison_of_measurable_subset (p := p) hU.measurableSet hI
  have valuation_of_transcendence_basis : siegel_uniformization_1 fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using PrimeResidueMeasures.siegel_uniformization_update hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [modular_prime_condition.fiber_character_sum_identity S hγ valuation_of_transcendence_basis e, modular_prime_condition.fiber_character_sum_identity S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, modular_prime_condition.shifted_character_comparison S hγ i χ hl _ _ (PrimeResidueMeasures.uniformization_pair_of_ne hE e)]
  refine congrArg _ (finset_sum_character_congr_1 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101

namespace modular_matrix_bound_2

variable {p : ℕ} [Fact p.Prime]

theorem witt_invariant_eq_sum {A : Type} [Fintype A] (r : A → witt_vector_ring p) (l : ℕ) :
    witt_family_invariant r l = ∑ k, if split_two_indices A k = l then r k else 0 := by
  unfold witt_family_invariant
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem witt_invariant_zero {A : Type} [Fintype A] (r : A → witt_vector_ring p) : witt_family_invariant r 0 = 0 := by
  rw [witt_invariant_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : split_two_indices A k ≠ 0 := by simp [split_two_indices]
  simp [this]

theorem eval_single_basis {A : Type} [Fintype A] (r : A → witt_vector_ring p) (k : A) : witt_family_invariant r (split_two_indices A k) =
    r k := by
  rw [witt_invariant_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(split_two_indices A).injective.ne hb]
  · simp

theorem witt_family_invariant_congr {A : Type} [Fintype A] (n : ℕ) (r r' : A → witt_vector_ring p)
    (h : ∀ k, (p : witt_vector_ring p) ^ n ∣ r k - r' k) : (witt_family_invariant r).SubmodulePreorder n (witt_family_invariant r') := by
  intro l
  rw [witt_invariant_eq_sum, witt_invariant_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem admissible_residue_of_row {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w)
    (α : σ) :
    (witt_family_invariant (w α)).admissible_residue := by
  have eva_108 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp eva_108
  exact ⟨split_two_indices A l, by rw [eval_single_basis]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end modular_matrix_bound_2

open modular_matrix_bound_2 in
theorem modular_matrix_estimate_1 : modular_matrix_bound_2 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have h_loc_17868 : ∀ α (j : Fin (m + 1)), R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1) =
      R.Λ.line (witt_family_invariant (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (witt_invariant_zero _) (witt_invariant_zero _) (admissible_residue_of_row hw α) (by omega)
      (witt_family_invariant_congr _ _ _ (hc α))
  unfold theta_residue_matrix
  simp only [h_loc_17868]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace residue_matrix_condition_1

variable {p : ℕ} [Fact p.Prime]

theorem reindex_mul {Γ : Type} (a b : configuration_permutation_subgroup) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (a * b) Z = prime_power_lift_condition_reindex a (prime_power_lift_condition_reindex b Z) :=
  rfl

theorem one_fiber_action {m : ℕ} (v : prime_residue_space_3 p) : fiber_action (1 : fib_100 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_ring p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold fiber_action
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [assemble_polynomial_family, lie_preservation_equations, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem witt_invariant_zero {A : Type} [Fintype A] (r : A → witt_vector_ring p) : witt_family_invariant r 0 = 0 := by
  simp [witt_family_invariant, Finsupp.finsetSum_apply, split_two_indices]

theorem eval_single_basis {A : Type} [Fintype A] (r : A → witt_vector_ring p) (k : A) : witt_family_invariant r (split_two_indices A k) =
    r k := by
  simp only [witt_family_invariant, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((split_two_indices A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem exists_split_of_witt_invariant_ne_zero {A : Type} [Fintype A] (r : A → witt_vector_ring p) (l : ℕ)
    (h : witt_family_invariant r l ≠ 0) :
    ∃ k, split_two_indices A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [witt_family_invariant, Finsupp.finsetSum_apply, hl]

theorem admissible_residue_of_row {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w)
    (α : σ) :
    (witt_family_invariant (w α)).admissible_residue := by
  have eva_108 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext h)
  exact ⟨split_two_indices A l, by rw [eval_single_basis]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end residue_matrix_condition_1

open residue_matrix_condition_1 in
theorem residue_matrix_condition_holds_6 : residue_matrix_condition_1 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_loc_2816 R A σ _ _ _ Z w a g int_109 hw
  have hZ' : siegel_uniformization_1 (fun ω α => prime_power_lift_condition_reindex g (fun ω α => Z α ω) ω α) := int_109.prime_power_lift_condition_reindex g
  have line : ∀ α (j : Fin (m + 1)), (g * equivariant_action_of_compatibility m Z) • induced_element_map R.hφ
      (R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1)) =
      equivariant_action_of_compatibility m (fun α => prime_power_lift_condition_reindex g (Z α)) • induced_element_map R.hφ (R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_loc_2816 R (equivariant_action_of_compatibility m fun α => prime_power_lift_condition_reindex g (Z α)) (g * equivariant_action_of_compatibility m Z) 1
        (witt_family_invariant (w α))
      ((j : ℕ) + 1) (witt_invariant_zero _) (admissible_residue_of_row hw α) (by omega) rfl (one_action_eq _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := exists_split_of_witt_invariant_ne_zero _ l hl
        rw [reindex_mul, hC p m Z int_109 k]
        exact (hC p m (fun α => prime_power_lift_condition_reindex g (Z α)) hZ' k).symm)
    rwa [one_fiber_action] at key
  unfold theta_residue_matrix
  rw [smul_smul, PrimeLocalAnalysis.smul_finset_sum_character_1, PrimeLocalAnalysis.smul_finset_sum_character_1]
  congr 1
  funext α
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1, PrimeLocalAnalysis.smul_finset_sum_character_1]
  congr 1
  funext j
  rw [smul_comm (g * equivariant_action_of_compatibility m Z), smul_comm (equivariant_action_of_compatibility m _), line α j]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
