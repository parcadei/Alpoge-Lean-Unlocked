module

public import P.ExistsUniformTraceBound_M92157
public import P.ExistsResidueSpecialization_M70545
public import P.ConfigurationConditionTransform_M24852

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

open Classical in
def exists_uniform_witnesses (x : configuration_space indexed_three_by_three_matrix) : Finset ℝ :=
  if h : ∃ E, configuration_level_condition x E then h.choose.filter fun e => ∀ E, configuration_level_condition x E → e ∈ E else ∅

open Classical in
def configuration_transfer (I : Finset indexed_three_by_three_matrix) (j : ℕ) (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) : Moc_101 (CMFieldProperties_1 I j) where
  L := Option E
  X := Option.rec (CMFieldProperties_1 I j) fun _ => AdmissibleSequenceBounds I j
  sum_index_eq := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.scaled_pair_sum (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * det_scaled_evaluations_eq_smul j, 0]
  wt _ _ := 0
  wei_121 := -configuration_statistic x I j

def configuration_valuation_transfer (I : Finset indexed_three_by_three_matrix) (j : ℕ) (x : configuration_space indexed_three_by_three_matrix) : Moc_101 (CMFieldProperties_1 I j) := configuration_transfer I j x (exists_uniform_witnesses x)

abbrev bounded_polynomial_field_transfer : Ultrafilter ℕ := hyperfilter ℕ

def preserves_flat (F : Flat) (r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) : Prop :=
  ∀ (I : Finset indexed_three_by_three_matrix) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix))
    (a : ι → Tag (configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ), (∀ k, configuration_constraint I (b k).c) → (∀ i, configuration_constraint I (a i).c) →
    Tendsto (fun j => (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer I j (b k).c).up (-(b k).h))
      (fun i => (configuration_valuation_transfer I j (a i).c).up (a i).h) m).ex F 1) bounded_polynomial_field_transfer (𝓝 (r.N b a m))

open Classical in
def product_index_transfer {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : Moc_101 (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  sum_index_eq := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * det_scaled_evaluations_eq_smul j, 0]
  wt _ _ := 0
  wei_121 := -(det_scaled_evaluations_eq_smul j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def refine_local_transfer {A : Type} [Fintype A] (c : Moc_101 A) (n : ℕ) (δ h : ℝ) : Moc_101 A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  sum_index_eq := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  wei_121 := n * c.wei_121

def flat_local_transfer_1 (F : Flat) (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) (b ε : ℝ) (Ξ j : ℕ) : Moc_101 (CMFieldProperties_1 I j) :=
  let τ := refine_local_transfer ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (Ξ * (1 + ε)))
    ⌊Real.exp (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.local_exponent_sum_sub_correction F)

structure GaussianMomentLimit (F : Flat) (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : Prop where
  one : ∀ y ≥ (0 : ℝ),
    Tendsto (fun j => (exi_114 1 (Moc_101.finite_family_of_curried_bounds _) (configuration_valuation_transfer I j (configuration_condition_transform x y))).ex F 1) bounded_polynomial_field_transfer
      (𝓝 (Real.exp (y ^ 2 * configuration_weight_3 I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β,
    Tendsto (fun j => (homogeneous_zero_of_linear_tests 1 (fun _ : Unit => Moc_101.finite_family_of_curried_bounds _)
      (fun o : Bool => if o then (configuration_valuation_transfer I j (configuration_condition_transform x y)).up β else Moc_101.finite_family_of_curried_bounds _)
      fun _ _ => 1).ex F 1) bounded_polynomial_field_transfer
    (𝓝 (complex_auxiliary_function_2 (y * configuration_weight_3 I x) β 0))

def iterated_finite_family_bound {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem eventually_product_iff {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S}
    {p : D × S → Prop} :
    (∀ᶠ z in (iterated_finite_family_bound 𝒟 𝒱 : Filter (D × S)), p z) ↔
      ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end Ari_102.FiniteConfigurations
