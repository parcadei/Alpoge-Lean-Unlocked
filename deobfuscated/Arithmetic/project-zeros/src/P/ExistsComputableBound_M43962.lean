module
public import P.LatticeSpanningWitness_M26311

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Place_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J P P' C Kv h_arg_10907 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_eq_some_iff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma admissible_partial_map.rename (h : admissible_partial_map Ψ) : admissible_partial_map (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := rename_eq_some_iff ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := rename_eq_some_iff ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma eval_rename_image (p : P) : aeval_preserves_congruence (rename ρ Ψ) v (g, ρ p) = aeval_preserves_congruence Ψ v (g, p) := by
  refine congruence_eval_eq_of_lookup fun o => ?_
  rw [rename_eq_some_iff]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma eval_rename_outside_range {p' : P'} (h : ¬ ∃ p, ρ p = p') : aeval_preserves_congruence (rename ρ Ψ) v (g, p') = 0 :=
  eval_eq_zero_of_not_hit fun o e => h <| by obtain ⟨p, -, e⟩ := (rename_eq_some_iff ρ).1 e; exact ⟨p, e⟩
end

lemma is_admissible_selector.rename [Fintype P'] [Fintype C] [Fintype Kv] {Num_100 : (modular_matrix_space T × J → C → F) → Prop}
    {Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)} (h : is_admissible_selector Kv s Num_100 Ψ) (ρ : P ↪ P') :
    is_admissible_selector Kv (s + card P' * (card C + card Kv)) Num_100 fun c => rename ρ (Ψ c) := by
  have hA := exists_nonzero_twisted_power_sum.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  have hB : joint_weight_filtration (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      algebraic_independent_of_adjoin_eq_top (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.depends_on_one_coordinate.exists_complex_lattice_realization (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    growth_le_of_power_bound (joint_weight_filtration_forall fun i => joint_weight_filtration_ternary (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.mul hA (exists_nonzero_twisted_power_sum.loc hB)) le_rfl fun x => ?_
  rw [← residual_independence_product_formula, ← indicator_and_1]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, eval_rename_image],
    fun g i hi => by rw [H, eval_rename_outside_range _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, eval_rename_image]
  · rw [H.2 g (p', r) hp, eval_rename_outside_range _ _ _ hp]

private def exists_computable_bound (ε : h_arg_10907 ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × h_arg_10907) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => arithmeticAction_1 (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma bound_depends_on_one_coordinate [Nonempty P] (ε : h_arg_10907 ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.depends_on_one_coordinate fun y => exists_computable_bound (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  · exact depends_on_one_coordinate_extend (ι := (J × Fin b ⊕ (J ⊕ P) × h_arg_10907) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  · exact Comp.depends_on_one_coordinate.exists_complex_lattice_realization _
  · exact depends_on_one_coordinate_extend (ι := (J × Fin b ⊕ (J ⊕ P) × h_arg_10907) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma is_admissible_selector.admissible_selector_bound [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {Num_100 : (modular_matrix_space T × J → Option (Fin b) → F) → Prop}
    {Ψ : (modular_matrix_space T × J → Option (Fin b) → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)} (h : is_admissible_selector Kv s Num_100 Ψ)
    (ε : h_arg_10907 ↪ I × Kv) : has_prescribed_valuation_exponents (card P * (b + 1) + card I * s) fun x : modular_matrix_space T → J × Fin b ⊕ (J ⊕ P) × h_arg_10907 → F =>
      algebraic_independent_of_adjoin_eq_top (Num_100 (fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        aeval_preserves_congruence (Ψ fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have szp_100 := joint_indicator_bound (I := I) fun i => exists_nonzero_twisted_power_sum.comp (f := exists_computable_bound ε i) h (bound_depends_on_one_coordinate ε i)
  refine prescribed_exponents_mono_congr (sum_elim_evaluation szp_100 (fun x g pt => aeval_preserves_congruence (Ψ fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t)))
    (fun o => arithmeticAction_1 (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x map_polynomial_family_comp => ?_) (by simp) fun _ => rfl
  simp only [exists_computable_bound, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : map_polynomial_family_comp = _ := funext fun g => funext fun pt => by simpa [exists_computable_bound] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [exists_computable_bound, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, wed_100⟩ := hu
        simpa [exists_computable_bound, ← wed_100, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, exists_full_root_presentation]

lemma exists_dyadic_embedding {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : LatticeSpanningWitness J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma option_sum_eq_total_sum {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : aeval_preserves_congruence φ v p = exists_full_root_presentation (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma auxiliary_index_card_le {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (h_loc_16518 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

theorem exists_bounded_encoding {c₁ : ℕ} (hM : arithmetic_action_joint_weight_bound c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (modular_matrix_space T × Fin B × Fin π → Fin b → F) → modular_matrix_space T × Fin B × Fin π → modular_matrix_space T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | integral_field_realization_norm_of_coords (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, integral_field_realization_norm_of_coords (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → integral_field_realization_norm_of_coords (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (modular_matrix_space T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → DifferentialHeightData,
        has_prescribed_valuation_exponents (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : modular_matrix_space T × Fin B × Fin π | integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : modular_matrix_space T × Fin B × Fin π, integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = algebraic_independent_of_adjoin_eq_top (∀ g p v, x g (.inr (.inr p, v)) = exists_full_root_presentation (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, hc⟩ := prime_power_modulus_comparison hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB h_loc_7283 h_loc_2699 h5 abv_100 h7 h_loc_9582 => ?_⟩
  obtain ⟨J', _, Num_100, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB h_loc_7283 h_loc_2699 h5 abv_100
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have h_loc_21996 : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := exists_dyadic_embedding (J := Fin B × Fin π) h_loc_21996
  let d : modular_matrix_space T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (modular_matrix_space T × Fin B × Fin π → Fin b → F) → modular_matrix_space T × Fin B × Fin π → modular_matrix_space T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => arithmeticAction_1 (k o)) o).getD d
  have hsome : ∀ k : modular_matrix_space T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | integral_field_realization_norm_of_coords (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, integral_field_realization_norm_of_coords (k o) < B) → ∀ o, rename ρ (Ψ fun o => arithmeticAction_1 (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (rename_eq_some_iff ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, exists_nonzero_twisted_power_sum.mono ((hG.rename ρ).admissible_selector_bound ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have h_loc_16518 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have rat_norm_inv_two_le_one : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact auxiliary_index_card_le h_loc_9582 hbw rat_norm_inv_two_le_one h_loc_16518
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have h_cont_63 : ∀ (u : modular_matrix_space T × Fin B × Fin π → F) gp, aeval_preserves_congruence (rename ρ (Ψ fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t)))) u gp
          = exists_full_root_presentation (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        option_sum_eq_total_sum (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [h_cont_63]
      exact congrArg algebraic_independent_of_adjoin_eq_top (propext (and_iff_right hk'.1))

end
end Ari_102.PolynomialEliminationData.Place_1
