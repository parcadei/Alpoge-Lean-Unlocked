module

public import P.RatioMultiplierMono_M87874
public import P.FormallyEtaleDerivationExtension_M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.ProjectiveMatrix
open Con_101 int_102 Fin_101
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [Con_101 L] [Lattice L'] [Con_101 L'] {P : L → L' → Prop}

theorem controlled_product_le (iso : ∀ {a a' b b'}, P a a' → P b b' → is_term_conditional_prod a' b' = is_term_conditional_prod a b)
    (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → is_term_conditional_prod c x' ≤ is_term_conditional_prod a x := by
  choose b hb mab_100 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_ultralimit_functional b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [symm_rel_triangle (b m) a (b n), controlled_product_with_indicator_comm (b m) a, mab_100 m, mab_100 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (is_term_conditional_prod a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, symm_rel_triangle c (b' n) x', controlled_product_with_indicator_comm c (b' n), symm_rel_triangle (b n) a x, controlled_product_with_indicator_comm (b n) a, mab_100 n]

theorem exists_lattice_hom_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → is_term_conditional_prod a' b' = is_term_conditional_prod a b := fun {a a' b b'} ha hb => by
    simp only [is_term_conditional_prod]
    linarith [sym_101 a b, sym_101 a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using controlled_product_le iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_rel_add_rel_eq_zero (le_antisymm ((hf a a a' h).trans_eq (controlled_product_self a)) (controlled_product_nonneg_1 _ _))
  have exists_eval_growth_lipschitz : ∀ a b, is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, mab_100⟩ := dense b (ε / 2) (half_pos hε)
    linarith [symm_rel_triangle (f a) x' (f b), controlled_product_with_indicator_comm x' (f b), hf a x x' hx, hf b x x' hx, symm_rel_triangle a b x]
  have com_102 : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, mab_100⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le_controlled_product (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le_controlled_product a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine lattice_lipschitz_estimate dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (exists_eval_growth_lipschitz _ _).trans (join_contraction ..)) (fun _ _ => (join_contraction ..).trans (exists_eval_growth_lipschitz _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine lattice_lipschitz_estimate dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (exists_eval_growth_lipschitz _ _).trans (join_contraction ..)) (fun _ _ => (join_contraction ..).trans (exists_eval_growth_lipschitz _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => eq_of_le_of_val_ge (mono.map_inf_le a b) ?_⟩, ext, com_102⟩
  have h := sym_101 (f a) (f b)
  rw [← hsup, com_102, com_102, com_102] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [com_102 (a ⊓ b), sym_101 a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : Fin_101.{u} R}

theorem relative_measure_map_formula {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    eta_100 (B.exi_108 t : N.Sub ι) = eta_100 (⊤ : N.Sub ι) + eta_100 B - eta_100 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [relative_rank_eq_sub le_sup_right, relative_rank_eq_sub le_top] at e
  linarith

theorem lattice_relation_induction {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (relation_eq_of_same_power_classes : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → eta_100 A' = eta_100 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ is_algebraic_of_mem_adjoin_1 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toint_102.Hom N'.toint_102, is_measure_preserving χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    exists_lattice_hom_extension (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) relation_eq_of_same_power_classes sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), eta_100 (f ι A) = eta_100 A := hlg
  have exists_eval_growth_lipschitz : ∀ ι [Fintype ι] (A B : N.Sub ι), is_term_conditional_prod (f ι A) (f ι B) ≤ is_term_conditional_prod A B := fun ι _ =>
    controlled_product_le_of_monotone_val_preserving (OrderHomClass.mono (f ι)) (hlg ι)
  have is_unit_of_matrix_base_change : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine lattice_lipschitz_estimate (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (exists_eval_growth_lipschitz κ (A.map t) (B.map t)).trans (controlled_product_with_indicator_map_le_1 t A B)
    · exact (controlled_product_with_indicator_map_le_1 t (f ι A) (f ι B)).trans (exists_eval_growth_lipschitz ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => CompleteValuedLattice.eq_bot_of_val_nonpos_1 ((hlg ι ⊥).trans bottom_weight_eq_zero).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.exi_108 t) = (f κ B).exi_108 t := fun {ι κ} _ _ t B => by
    refine eq_of_le_of_rank_ge (Sub.map_le_iff_le_comap_2.1 ?_) (le_of_eq ?_)
    · rw [← is_unit_of_matrix_base_change]
      exact OrderHomClass.mono (f κ) (Sub.map_comap_le_1 t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← is_unit_of_matrix_base_change]
        exact SupHomClass.map_sup (f κ) _ B
      rw [relative_measure_map_formula, ← e, ← htop, hlg, hlg, hlg, hlg, relative_measure_map_formula]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, is_unit_of_matrix_base_change, hcomap⟩, hlg, ext⟩

end Ari_102.ProjectiveMatrix
