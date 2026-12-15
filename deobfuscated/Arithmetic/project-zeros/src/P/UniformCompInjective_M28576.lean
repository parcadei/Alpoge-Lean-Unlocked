module

public import P.PolynomialLocusNormSumBound_M98809
import P.SumCharacterMap_M52599

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}


namespace ReductionMeasure

theorem polynomial_locus_norm_sum_bound {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, exists_square_parameter_configuration, a => by simp
  | m + 1, f, hf, Z, e, exists_square_parameter_configuration, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := polynomial_locus_norm_sum_bound m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.val_castSucc] using exists_square_parameter_configuration (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := exists_square_parameter_configuration (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem injective_triangular_update {ι R : Type} [Ring R] {r : ℕ} (rk : ι → Fin (r + 1)) (u : ι → Rˣ)
    (ψ : ι → (ι → R) → R) (hψ : ∀ x (X X' : ι → R), (∀ x', rk x' < rk x → X x' = X' x') → ψ x X = ψ x X') :
    Function.Injective fun (X : ι → R) x => (u x : R) * X x + ψ x X := by
  intro X X' h
  have key : ∀ k : ℕ, ∀ x, (rk x : ℕ) = k → X x = X' x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      have hl : ∀ x', rk x' < rk x → X x' = X' x' := fun x' hx' =>
        ih (rk x') (hx ▸ (Fin.lt_def.1 hx')) x' rfl
      have hx := congrFun h x
      simp only at hx
      rw [hψ x X X' hl] at hx
      exact (Units.mul_right_inj (u x)).1 (add_right_cancel hx)
  funext x
  exact key _ x rfl

variable {n : ℕ}

theorem finite_box_estimate {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] {r : ℕ} (rk : ι → Fin (r + 1))
    {V : characteristic_locus → Θ} {E : characteristic_locus → ι → ZMod (p ^ n)} (h_le_6567 : siegel_uniformization_1 (exi_114 E V)) (u : ι → (ZMod (p ^ n))ˣ)
    (ψ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hψ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → ψ x t X = ψ x t X') :
    siegel_uniformization_1 fun ω x => (u x : ZMod (p ^ n)) * E ω x + ψ x (V ω) (E ω) := by
  let e : Θ → (ι → ZMod (p ^ n)) ≃ (ι → ZMod (p ^ n)) := fun t =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
      (injective_triangular_update rk u (fun x X => ψ x t X) fun x X X' h => hψ x t X X' h))
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (h_le_6567.finite_polynomial_system_estimate e)

theorem uniform_comp_injective {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    {F : characteristic_locus → ι → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) : siegel_uniformization_1 fun ω (x : {x // P x}) => F ω x := by
  let f : (ι → ZMod (p ^ n)) →+ ({x // P x} → ZMod (p ^ n)) :=
    { toFun := fun X x => X x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := fun Y =>
    ⟨fun x => if h : P x then Y ⟨x, h⟩ else 0, by funext x; simp [f, x.2]⟩
  exact hF.comp (prime_condition_of_surjective f hs)

theorem even_theta_filter_estimate (S : DerivationEmbeddingInvariance D) {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ x, Q x ↔ ¬ P x) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, com_125.nonnegative_function_family_bound n (A x))
    {F : characteristic_locus → ι → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // P x} => A x) (fun ω x => F ω x) ⊞₂
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // Q x} => A x) (fun ω x => F ω x) := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (n := n) (E := fun α ω => F ω α) hF
  have hu := fun α => hmem α _ (com_125.Cone.cone_of_nonnegative_family S (hA α) (E := fun ω => F ω α))
  have huniv : (Finset.univ : Finset ι) = Finset.univ.map (Function.Embedding.subtype P) ∪
      Finset.univ.map (Function.Embedding.subtype Q) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype, true_and,
      true_iff]
    by_cases h : P x
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x, (hPQ x).2 h⟩, rfl⟩
  have hd : Disjoint (Finset.univ.map (Function.Embedding.subtype P))
      (Finset.univ.map (Function.Embedding.subtype Q)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and] at ha hb
    obtain ⟨⟨a, hPa⟩, rfl⟩ := ha
    obtain ⟨⟨b, hQb⟩, hb⟩ := hb
    simp only at hb
    subst hb
    exact (hPQ b).1 hQb hPa
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt]
  rw [huniv, h_arg_13434.disjoint_union_character hd (fun i _ => hu i), h_arg_13434.sum_character_map _ (fun i _ => hu _),
    h_arg_13434.sum_character_map _ (fun i _ => hu _)]
  rfl

end ReductionMeasure


end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation
