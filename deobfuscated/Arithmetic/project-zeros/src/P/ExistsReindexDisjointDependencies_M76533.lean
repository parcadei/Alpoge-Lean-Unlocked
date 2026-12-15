module
public import P.ExistsValuationComparisonFamily_M93186
import P.ExistsSiegelCombinationMatrix_M67877

@[expose] public section
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

theorem uniformization_reduce_pow {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    siegel_uniformization_1 fun ω α => dist_le_of_rare_residue_error p (k α) (E α ω) :=
  hE.comp <| prime_condition_of_surjective (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => dist_le_of_rare_residue_error p (k α) (x α))
    fun _ _ => funext fun α => residue_reduction_add (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [prime_power_reduction_eq_cast_hom (hk α)]⟩

theorem uniformization_linear_combination_1 (hE : siegel_uniformization_1 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| prime_condition_of_surjective (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem uniformization_true (hE : siegel_uniformization_1 fun ω α => E α ω) (β : σ) : siegel_uniformization_1 fun ω (_ : Unit) => E (β, true) ω :=
  ((joint_iff_marginals_and_independence.1 hE).1 (β, true)).comp (uniform_fibers_of_equiv (Equiv.funUnique Unit _).symm)

theorem exists_reindex_disjoint_dependencies {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : residue_coordinate_space), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators (p ^ (j β + 1)) (ι β (Bool.toNat b))) = dist_le_of_rare_residue_error p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := number_field_zeta_condition.FiniteMeasureSpaces.siegel_uniformization_of_generators (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have polynomial_bound_of_height_one := uniformization_reduce_pow hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 polynomial_bound_of_height_one.1 (FiniteMeasureModels.uniformizations_equivalent names polynomial_bound_of_height_one)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_of_disjoint_embedding_ranges {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (prime_measure_indices q ι d) (prime_measure_indices q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem primitive_of_coordinate_one {a : weighted_polynomial_submodule_of_lattice_pairs p m} {l : ℕ} (h : a l = 1) : matrix_absolute_value_condition_1 a :=
  primitive_iff_reduction_ne_zero.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [reduce_finsupp_mod_prime, h, admissible_ray_of_local_bounds, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem linear_combination_absolute_value (y : ZMod (p ^ (m + 1))) : matrix_absolute_value_condition_1 (lie_preservation_equations 0 + y • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  primitive_of_coordinate_one (l := 0) (by simp [lie_preservation_equations])

theorem second_absolute_value_condition : matrix_absolute_value_condition_1 (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  primitive_of_coordinate_one (l := 1) (by simp [lie_preservation_equations])

end Ari_102.Pri_101
