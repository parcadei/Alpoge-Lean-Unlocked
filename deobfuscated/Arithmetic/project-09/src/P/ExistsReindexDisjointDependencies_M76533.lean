module
public import P.ExistsValuationComparisonFamily_M93186
import P.ExistsSiegelCombinationMatrix_M67877

@[expose] public section
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

theorem uniformization_reduce_pow {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : siegel_uniformization_1 fun ω α => dist_le_of_rare_residue_error p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (prime_condition_of_surjective
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [prime_power_reduction_eq_cast_hom (hk _)]
  exact this

theorem uniformization_linear_combination_1 (hE : siegel_uniformization_1 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (prime_condition_of_surjective (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem uniformization_true (hE : siegel_uniformization_1 fun ω α => E α ω) (β : σ) : siegel_uniformization_1 fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (prime_condition_of_surjective (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem exists_reindex_disjoint_dependencies {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : residue_coordinate_space), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators (p ^ (j β + 1)) (ι β (Bool.toNat b))) = dist_le_of_rare_residue_error p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := number_field_zeta_condition.FiniteMeasureSpaces.siegel_uniformization_of_generators (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have polynomial_bound_of_height_one := uniformization_reduce_pow hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 polynomial_bound_of_height_one.1 (FiniteMeasureModels.uniformizations_equivalent names polynomial_bound_of_height_one)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_of_disjoint_embedding_ranges {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (prime_measure_indices q ι d) (prime_measure_indices q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem primitive_of_coordinate_one {a : weighted_polynomial_submodule_of_lattice_pairs p m} {l : ℕ} (h : a l = 1) : matrix_absolute_value_condition_1 a := by
  refine primitive_iff_reduction_ne_zero.2 fun e => (is_unit_iff_reduction_ne_zero (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem linear_combination_absolute_value (y : ZMod (p ^ (m + 1))) : matrix_absolute_value_condition_1 (lie_preservation_equations 0 + y • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  primitive_of_coordinate_one (l := 0) (by simp)
theorem second_absolute_value_condition : matrix_absolute_value_condition_1 (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) := primitive_of_coordinate_one (l := 1) (by simp)

end Ari_102.Pri_101
