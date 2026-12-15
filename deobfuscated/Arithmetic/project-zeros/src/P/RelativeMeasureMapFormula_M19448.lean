module

public import P.RatioMultiplierMono_M87874
public import P.FormallyEtaleDerivationExtension_M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.ProjectiveMatrix
open Con_101 int_102 Fin_101
open OrderDual (ofDual toDual)
universe u

@[reducible] private def dual_continuous_lattice_valuation (L : Type*) [Lattice L] [Con_101 L] : Con_101 Lᵒᵈ where
  val a := -val (ofDual a)
  sym_101 a b := by
    rw [← neg_add, ← neg_add, ← Con_101.sym_101 (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (Con_101.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := Con_101.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := Con_101.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [Con_101 L] [Lattice L'] [Con_101 L'] {P : L → L' → Prop}

theorem controlled_product_le (iso : ∀ {a a' b b'}, P a a' → P b b' → is_term_conditional_prod a' b' = is_term_conditional_prod a b)
    (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → is_term_conditional_prod c x' ≤ is_term_conditional_prod a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => is_term_conditional_prod a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Con_101.controlled_product_nonneg_1 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := Con_101.exists_ultralimit_functional b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [Con_101.symm_rel_triangle (b m) a (b n), Con_101.controlled_product_with_indicator_comm (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => is_term_conditional_prod (b' n) c + is_term_conditional_prod a (b n) + is_term_conditional_prod a x)
    (by simpa using (hc.add hda).add_const (is_term_conditional_prod a x)) fun n => ?_⟩
  linarith [Con_101.symm_rel_triangle c (b' n) x', Con_101.symm_rel_triangle (b n) a x, Con_101.controlled_product_with_indicator_comm c (b' n),
    Con_101.controlled_product_with_indicator_comm (b n) a, iso (hP n) hx]

theorem exists_lattice_hom_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := dual_continuous_lattice_valuation L
  let _ := dual_continuous_lattice_valuation L'
  obtain ⟨f, hfP, hfv, h_arg_14096⟩ := Con_101.formally_etale_derivation_extension (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => h_arg_14096 (toDual a) (toDual b)⟩
  have wed_100 : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => Con_101.eq_of_le_of_val_ge
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), wed_100⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [Con_101.sym_101 (g a) (g b), Con_101.sym_101 a b, wed_100 a, wed_100 b, wed_100 (a ⊔ b), wed_100 (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : Fin_101.{u} R}

theorem relative_measure_map_formula {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    eta_100 (B.exi_108 t : N.Sub ι) =
      eta_100 (⊤ : N.Sub ι) + eta_100 B - eta_100 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := Fin_101.weight_eq_map_add_inf_ker t (B.exi_108 t : N.Sub ι)
  have h2 := Fin_101.weight_eq_map_add_inf_ker t (⊤ : N.Sub ι)
  rw [int_102.Sub.map_inf_preimage_eq, inf_of_le_right (int_102.Sub.monotone_setoid_comap t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [Fin_101.weight_sup_add_weight_inf ((⊤ : N.Sub ι).map t) B]

theorem lattice_relation_induction {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (relation_eq_of_same_power_classes : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → eta_100 A' = eta_100 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ is_algebraic_of_mem_adjoin_1 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toint_102.Hom N'.toint_102, is_measure_preserving χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, wed_100⟩ := exists_lattice_hom_extension (P := P ι) (fun h => by simpa [val_eq_ratio_multiplier] using relation_eq_of_same_power_classes h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), CompleteValuedLattice.eq_bot_of_val_nonpos_1 ((wed_100 ⊥).trans ((val_eq_ratio_multiplier _).trans Fin_101.bottom_weight_eq_zero)).le⟩,
      hP, wed_100⟩
  choose F hP wed_100 using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, eta_100 (F ι A) = eta_100 A := fun ι _ A => by
    simpa [val_eq_ratio_multiplier] using wed_100 ι A
  have is_unit_of_matrix_base_change : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => Con_101.lattice_lipschitz_estimate (dense _)
    (fun A B => (Con_101.controlled_product_le_of_monotone_val_preserving (OrderHomClass.mono _) (wed_100 _) _ _).trans (Fin_101.controlled_product_with_indicator_map_le_1 t A B))
    (fun A B => (Fin_101.controlled_product_with_indicator_map_le_1 t _ _).trans (Con_101.controlled_product_le_of_monotone_val_preserving (OrderHomClass.mono _) (wed_100 _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.exi_108 t) = (F κ B).exi_108 t := fun t B => by
    refine Fin_101.eq_of_le_of_rank_ge ((int_102.Sub.le_comap_map_1 t _).trans ?_) (le_of_eq ?_)
    · rw [← is_unit_of_matrix_base_change]; exact int_102.Sub.monotone_setoid_comap t (OrderHomClass.mono _ (int_102.Sub.map_comap_le_1 t B))
    · rw [hlg, relative_measure_map_formula, relative_measure_map_formula, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, is_unit_of_matrix_base_change,
      TopHomClass.map_top]
  exact ⟨⟨F, is_unit_of_matrix_base_change, hcomap⟩, hlg, hP⟩

end Ari_102.ProjectiveMatrix
