import Mathlib

open scoped IsMulCommutative

namespace BarelyTransitive

private theorem pow_ne_one_of_torsionFree {G : Type*} [Group G]
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) {g : G}
    (nontrivial : g ≠ 1) {n : ℕ} (positive : 0 < n) : g ^ n ≠ 1 :=
  fun h => nontrivial (tf g (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, h⟩))

theorem virtually_cyclic_commutative_of_torsionFree {G : Type*} [Group G]
    [Group.IsVirtuallyCyclic G] (tf : ∀ g : G, IsOfFinOrder g → g = 1) :
    IsMulCommutative G := by
  obtain ⟨C, cyclic, finiteIndex, normal⟩ :=
    Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  have center : C ≤ Subgroup.center G := by
    intro v vMem
    apply Subgroup.mem_center_iff.mpr
    intro g
    by_cases gOne : g = 1
    · simp [gOne]
    let d := C.index
    have dPositive : 0 < d := Nat.pos_of_ne_zero finiteIndex.index_ne_zero
    let h : C := ⟨g ^ d, C.pow_index_mem g⟩
    have hNontrivial : h ≠ 1 := by
      intro hOne
      exact pow_ne_one_of_torsionFree tf gOne dPositive (congrArg Subtype.val hOne)
    let f : MulAut C := MulAut.conjNormal g
    have fixesH : f h = h := by
      apply Subtype.ext
      change g * g ^ d * g⁻¹ = g ^ d
      rw [(Commute.refl g |>.pow_right d).eq, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨c, gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    have exp (a : C) : ∃ k : ℤ, c ^ k = a :=
      Subgroup.mem_zpowers_iff.mp (gen.symm ▸ Subgroup.mem_top a)
    obtain ⟨k, kEq⟩ := exp h
    obtain ⟨j, jEq⟩ := exp (f c)
    have kNonzero : k ≠ 0 := by
      intro equal
      apply hNontrivial
      simpa [equal] using kEq.symm
    have cNontrivial : (c : G) ≠ 1 := by
      intro equal
      apply hNontrivial
      have cOne : c = 1 := Subtype.ext equal
      simpa [cOne] using kEq.symm
    have cInfinite : ¬ IsOfFinOrder c := by
      intro finite
      obtain ⟨n, positive, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
      exact pow_ne_one_of_torsionFree tf cNontrivial positive
        (congrArg Subtype.val hn)
    have powers : c ^ (j * k) = c ^ k := by
      rw [zpow_mul, jEq, ← map_zpow, kEq, fixesH]
    have jEqOne : j = 1 := by
      have exponents := (injective_zpow_iff_not_isOfFinOrder.mpr cInfinite) powers
      exact mul_right_cancel₀ kNonzero (exponents.trans (one_mul k).symm)
    have fixesC : f c = c := by simpa [jEqOne] using jEq.symm
    obtain ⟨l, lEq⟩ := exp ⟨v, vMem⟩
    have fixesV : f ⟨v, vMem⟩ = ⟨v, vMem⟩ := by
      rw [← lEq, map_zpow, fixesC]
    have conjugates : g * v * g⁻¹ = v := congrArg Subtype.val fixesV
    calc
      g * v = (g * v * g⁻¹) * g := by group
      _ = v * g := by rw [conjugates]
  let : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_le center
  let f := MonoidHom.transferCenterPow G
  have fInjective : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro g mapOne
    apply tf g
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(Subgroup.center G).index,
      Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, ?_⟩
    exact congrArg Subtype.val mapOne
  exact ⟨⟨fun a b => fInjective (by rw [map_mul, map_mul, mul_comm])⟩⟩

private theorem no_cyclic_subgroup_of_finite_intersections {G : Type*}
    [Group G] [Nontrivial G]
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (centerless : Subgroup.center G = ⊥)
    (K : Subgroup G) (cyclic : IsCyclic K)
    (finiteIntersection : ∀ H : Subgroup G, H ≠ ⊤ → (K.subgroupOf H).FiniteIndex) :
    False := by
  have notComm : ¬ IsMulCommutative G := by
    intro comm
    have top : Subgroup.center G = ⊤ := Subgroup.center_eq_top_iff.mpr comm
    exact bot_ne_top (centerless.symm.trans top)
  have properComm (H : Subgroup G) (proper : H ≠ ⊤) : IsMulCommutative H := by
    let D := K.subgroupOf H
    let inclusion : D →* K := (H.subtype.comp D.subtype).codRestrict K (fun d => d.2)
    have dCyclic : IsCyclic D := isCyclic_of_injective inclusion (fun u v eq => by
      apply Subtype.ext
      apply Subtype.ext
      have onValues := congrArg (fun t : K => (t : G)) eq
      exact onValues)
    let : Group.IsVirtuallyCyclic H := ⟨⟨D, dCyclic, finiteIntersection H proper⟩⟩
    apply virtually_cyclic_commutative_of_torsionFree
    intro g hg
    obtain ⟨n, positive, power⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    exact Subtype.ext (tf g (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, positive, congrArg (fun h : H => (h : G)) power⟩))
  obtain ⟨a, b, separate⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra! hc
    exact notComm ⟨⟨hc⟩⟩
  have aNontrivial : a ≠ 1 := by
    intro h
    simp [h] at separate
  have bNontrivial : b ≠ 1 := by
    intro h
    simp [h] at separate
  have somePower (g : G) : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
    let H := Subgroup.zpowers g
    have proper : H ≠ ⊤ := fun h =>
      notComm (by
        let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, h⟩
        infer_instance)
    have idx := Subgroup.finiteIndex_iff.mp (finiteIntersection H proper)
    obtain ⟨n, positive, _, membership⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero idx
      (Subgroup.mem_zpowers g)
    exact ⟨n, positive, membership.1⟩
  obtain ⟨m, mPositive, aPower⟩ := somePower a
  obtain ⟨n, nPositive, bPower⟩ := somePower b
  obtain ⟨c, gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  have exp (v : K) : ∃ j : ℤ, ((c : K) : G) ^ j = (v : G) := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (gen.symm ▸ Subgroup.mem_top v)
    exact ⟨j, congrArg Subtype.val hj⟩
  obtain ⟨k, kEq⟩ := exp ⟨a ^ m, aPower⟩
  obtain ⟨l, lEq⟩ := exp ⟨b ^ n, bPower⟩
  change ((c : K) : G) ^ k = a ^ m at kEq
  change ((c : K) : G) ^ l = b ^ n at lEq
  have lNonzero : l ≠ 0 := by
    intro eq
    exact pow_ne_one_of_torsionFree tf bNontrivial nPositive (by simpa [eq] using lEq.symm)
  let w := (a ^ m) ^ l
  have common : w = (b ^ n) ^ k := by
    change (a ^ m) ^ l = (b ^ n) ^ k
    rw [← kEq, ← lEq, ← zpow_mul, ← zpow_mul, mul_comm k l]
  have wNontrivial : w ≠ 1 := by
    have infinite : ¬ IsOfFinOrder (a ^ m) := fun h =>
      pow_ne_one_of_torsionFree tf aNontrivial mPositive (tf _ h)
    intro h
    exact lNonzero ((injective_zpow_iff_not_isOfFinOrder.mpr infinite) (h.trans (zpow_zero _).symm))
  let L := Subgroup.closure ({a, b} : Set G)
  have generate : L = ⊤ := by
    by_contra proper
    let : IsMulCommutative L := properComm L proper
    let aIn : L := ⟨a, Subgroup.subset_closure (by simp)⟩
    let bIn : L := ⟨b, Subgroup.subset_closure (by simp)⟩
    exact separate (congrArg Subtype.val (mul_comm aIn bIn))
  have aComm : Commute a w := ((Commute.refl a).pow_right m).zpow_right l
  have bComm : Commute b w := by
    rw [common]
    exact ((Commute.refl b).pow_right n).zpow_right k
  have centralizes : L ≤ Subgroup.centralizer ({w} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact Subgroup.mem_centralizer_singleton_iff.mpr aComm.eq
    · exact Subgroup.mem_centralizer_singleton_iff.mpr bComm.eq
  have inCenter : w ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (centralizes (generate.symm ▸ Subgroup.mem_top g))
  exact wNontrivial (Subgroup.mem_bot.mp (centerless ▸ inCenter))

theorem not_isVirtuallyCyclic_stabilizer_of_finite_proper_orbits {G X : Type*}
    [Group G] [MulAction G X] [Nontrivial G]
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (centerless : Subgroup.center G = ⊥)
    (finiteOrbits : ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : X,
      (Set.range fun h : H => (h : G) • x).Finite) (x : X) :
    ¬ Group.IsVirtuallyCyclic (MulAction.stabilizer G x) := by
  let K := MulAction.stabilizer G x
  intro virtual
  obtain ⟨C, cyclic, finiteIndex⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex K
  let A := C.map K.subtype
  have cyclicA : IsCyclic A := by
    let : IsCyclic C := cyclic
    exact isCyclic_of_surjective (K.subtype.subgroupMap C) (K.subtype.subgroupMap_surjective C)
  have pullback : A.subgroupOf K = C := by
    ext g
    change (g : G) ∈ C.map K.subtype ↔ g ∈ C
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨h, member, equal⟩ => (Subtype.ext equal : h = g) ▸ member,
      fun member => ⟨g, member, rfl⟩⟩
  have relative : A.IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr (pullback.symm ▸ finiteIndex)
  apply no_cyclic_subgroup_of_finite_intersections tf centerless A cyclicA
  intro H proper
  apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
  apply relative.trans
  apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
  rw [Subgroup.finiteIndex_iff]
  change ((MulAction.stabilizer G x).subgroupOf H).index ≠ 0
  rw [MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self x) (finiteOrbits H proper x)

theorem stabilizer_not_virtually_cyclic {G X : Type*}
    [Group G] [MulAction G X] [Nontrivial G]
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (faithful : ∀ g h : G, (∀ x : X, g • x = h • x) → g = h)
    (transitive : ∀ x y : X, ∃ g : G, g • x = y)
    (finiteOrbits : ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : X,
      (Set.range fun h : H => (h : G) • x).Finite) (x : X) :
    ¬ Group.IsVirtuallyCyclic (MulAction.stabilizer G x) := by
  apply not_isVirtuallyCyclic_stabilizer_of_finite_proper_orbits tf _ finiteOrbits
  apply le_antisymm _ bot_le
  intro z central
  by_contra zNontrivial
  have zInfinite : ¬ IsOfFinOrder z := fun hz => zNontrivial (tf z hz)
  let H := Subgroup.zpowers (z ^ 2)
  have proper : H ≠ ⊤ := by
    intro h
    obtain ⟨k, power⟩ := Subgroup.mem_zpowers_iff.mp
      (show z ∈ H from h.symm ▸ Subgroup.mem_top z)
    have exponents : (2 : ℤ) * k = 1 := by
      apply injective_zpow_iff_not_isOfFinOrder.mpr zInfinite
      change z ^ ((2 : ℤ) * k) = z ^ (1 : ℤ)
      rw [zpow_mul, zpow_one]
      exact_mod_cast power
    omega
  let O := MulAction.orbit H x
  let : Finite O := Set.finite_coe_iff.mpr (finiteOrbits H proper x)
  let perm := MulAction.toPermHom H O
  let h : H := ⟨z ^ 2, Subgroup.mem_zpowers _⟩
  let n := Nat.card (Equiv.Perm O)
  have permPow : (perm h) ^ n = 1 := pow_card_eq_one'
  rw [← map_pow] at permPow
  let base : O := ⟨x, MulAction.mem_orbit_self x⟩
  have fixesBase : (z ^ 2) ^ n • x = x :=
    congrArg (fun f : Equiv.Perm O => (f base).val) permPow
  have every : ∀ y : X, (z ^ 2) ^ n • y = (1 : G) • y := by
    intro y
    obtain ⟨g, rfl⟩ := transitive x y
    have commute : Commute g ((z ^ 2) ^ n) :=
      ((show Commute g z from Subgroup.mem_center_iff.mp central g).pow_right 2).pow_right n
    rw [one_smul, ← mul_smul, ← commute.eq, mul_smul, fixesBase]
  have positive : 0 < n := Nat.card_pos
  apply zNontrivial
  apply tf z
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by positivity, by
    rw [pow_mul]
    exact faithful _ _ every⟩

end BarelyTransitive

#print axioms BarelyTransitive.virtually_cyclic_commutative_of_torsionFree

#print axioms BarelyTransitive.not_isVirtuallyCyclic_stabilizer_of_finite_proper_orbits

#print axioms BarelyTransitive.stabilizer_not_virtually_cyclic
