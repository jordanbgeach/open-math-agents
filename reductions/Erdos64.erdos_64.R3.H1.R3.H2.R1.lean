import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Temeller degree 4 at diameter 3, David I. Goldstick, Apache-2.0
(https://github.com/innov8ion/erdos64-diam3). -/
namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
private def bit (m i:Nat):Bool:=Nat.land m (Nat.shiftLeft 1 (i%6)) != 0
private def lowest (m:Nat):Nat:=Nat.land m (Nat.xor m (m-1))
private def embed (fuel free k acc:Nat):Nat :=
  match fuel with
 |0=>acc
 |fuel+1 =>
    if free=0 then acc else
      let b:=lowest free
      embed fuel (free-b) (k/2) (if Nat.land k 1=0 then acc else Nat.lor acc b)
private def popc (fuel free acc:Nat):Nat :=
  match fuel with
 |0=>acc
 |fuel+1 =>
    if free=0 then acc else popc fuel (free-lowest free) (acc+1)
private def banA (ae:Nat):Nat :=
  (if bit ae 0 then (1 <<< 0) ||| (1 <<< 5) else 0) |||
  (if bit ae 1 then (1 <<< 1) ||| (1 <<< 0) else 0) |||
  (if bit ae 2 then (1 <<< 2) ||| (1 <<< 1) else 0) |||
  (if bit ae 3 then (1 <<< 3) ||| (1 <<< 2) else 0) |||
  (if bit ae 4 then (1 <<< 4) ||| (1 <<< 3) else 0) |||
  (if bit ae 5 then (1 <<< 5) ||| (1 <<< 4) else 0)
private def banF (fe:Nat):Nat :=
  (if bit fe 0 then (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 4) ||| (1 <<< 5) else 0) |||
  (if bit fe 1 then (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 5) ||| (1 <<< 0) else 0) |||
  (if bit fe 2 then (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 0) ||| (1 <<< 1) else 0) |||
  (if bit fe 3 then (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 1) ||| (1 <<< 2) else 0) |||
  (if bit fe 4 then (1 <<< 4) ||| (1 <<< 5) ||| (1 <<< 2) ||| (1 <<< 3) else 0) |||
  (if bit fe 5 then (1 <<< 5) ||| (1 <<< 0) ||| (1 <<< 3) ||| (1 <<< 4) else 0)
private def covN (a f diam:Nat):Nat :=
  let cb (t:Nat):Nat :=
    if bit a t || bit a ((t+5)%6) || bit f t || bit f ((t+4)%6) ||
        bit diam t || bit diam ((t+3)%6) then 1 else 0
  cb 0+cb 1+cb 2+cb 3+cb 4+cb 5
private def crossAt (ae ao fe fo t:Nat):Bool :=
  !(bit ae t && (bit fo ((t+1)%6) || bit fo ((t+5)%6))) &&
  !(bit ao t && (bit fe t || bit fe ((t+2)%6))) &&
  !(bit ae t && bit fe ((t+2)%6)) && !(bit ao t && bit fo ((t+2)%6))
private def crossOk (ae ao fe fo:Nat):Bool :=
  crossAt ae ao fe fo 0 && crossAt ae ao fe fo 1 && crossAt ae ao fe fo 2 &&
    crossAt ae ao fe fo 3 && crossAt ae ao fe fo 4 && crossAt ae ao fe fo 5
private def diff12 (x y:Nat):Nat:=(x+12-y)%12
private def asBad (a s:Nat):Bool:=diff12 s a == 1 || diff12 s a == 7
private def fsBad (f s:Nat):Bool :=
  let d:=diff12 f s
  d == 0 || d == 1 || d == 2 || d == 4 || d == 6 || d == 7 || d == 8 || d == 10
private def sLab (side i:Nat):Nat:=if side=0 then 2*i else 2*i+1
private def asOk (ae ao side mask:Nat):Bool :=
  let chkA (a:Nat):Bool :=
    (!(bit mask 0) || !asBad a (sLab side 0)) &&
    (!(bit mask 1) || !asBad a (sLab side 1)) &&
    (!(bit mask 2) || !asBad a (sLab side 2))
  let chk (t:Nat):Bool :=
    (!(bit ae t) || chkA (2*t)) && (!(bit ao t) || chkA (2*t+1))
  chk 0 && chk 1 && chk 2 && chk 3 && chk 4 && chk 5
private def fsOk (fe fo side mask:Nat):Bool :=
  let chkF (f:Nat):Bool :=
    (!(bit mask 0) || !fsBad f (sLab side 0)) &&
    (!(bit mask 1) || !fsBad f (sLab side 1)) &&
    (!(bit mask 2) || !fsBad f (sLab side 2))
  let chk (t:Nat):Bool :=
    (!(bit fe t) || chkF (2*t)) && (!(bit fo t) || chkF (2*t+1))
  chk 0 && chk 1 && chk 2 && chk 3 && chk 4 && chk 5
private def one (ae ao fe fo side mask:Nat):Bool :=
  let de:=if side=0 then mask else 0
  let do_:=if side=1 then mask else 0
  let ce:=covN ae fe de
  let co:=covN ao fo do_
  !(crossOk ae ao fe fo) || !(asOk ae ao side mask) || !(fsOk fe fo side mask) || ce+co≤10
private def sideAt (ae ao fe fo i:Nat):Bool :=
  one ae ao fe fo (i/8) (i%8)
private def sidesFrom (ae ao fe fo i:Nat):Bool :=
  match i with
 |0=>true
 |i+1=>sideAt ae ao fe fo i && sidesFrom ae ao fe fo i
private def sides (ae ao fe fo:Nat):Bool:=sidesFrom ae ao fe fo 16
private def loopAo (k ae fe fo free:Nat):Bool :=
  match k with
 |0=>true
 |k+1=>sides ae (embed 6 free k 0) fe fo && loopAo k ae fe fo free
private def loopAe (k fe fo:Nat):Bool :=
  match k with
 |0=>true
 |k+1 =>
    let free:=Nat.xor 63 (banA k)
    loopAo (Nat.shiftLeft 1 (popc 6 free 0)) k fe fo free && loopAe k fe fo
private def loopFo (k fe free:Nat):Bool :=
  match k with
 |0=>true
 |k+1=>loopAe 64 fe (embed 6 free k 0) && loopFo k fe free
private def foAt (k:Nat):Bool:=
 let free:=Nat.xor 63 (banF k)
 loopFo (Nat.shiftLeft 1 (popc 6 free 0)) k free
private def loopFe (k:Nat):Bool:=match k with|0=>true|k+1=>foAt k && loopFe k
private def seg (s n:Nat):Bool:=match n with|0=>true|n+1=>foAt (s+n) && seg s n
open SimpleGraph
private abbrev nbh {V:Type*} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) :=
  G.neighborFinset v
private abbrev mNb {V:Type*} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (v w:V) :=
  mem_neighborFinset G v w
section Helpers
variable {V:Type*} {G:SimpleGraph V}
private lemma e4 {v0 v1 v2 v3:V}
  (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3) (h30:G.Adj v3 v0)
  (h02:v0≠v2) (h13:v1≠v3) :
  ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4:=by
 have h01':v0≠v1:=h01.ne
 have h12':v1≠v2:=h12.ne
 have h23':v2≠v3:=h23.ne
 have h30':v3≠v0:=h30.ne
 let c:G.Walk v0 v0 :=
  Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
 refine ⟨v0,c,?_,rfl⟩
 rw [Walk.isCycle_def]
 refine ⟨⟨?_⟩,by simp [c],?_⟩
 · simp [c,Walk.edges,h01',h01'.symm,h12',h23',h30',h30'.symm,h02,h02.symm,h13]
 · simp [c,Walk.support,h01'.symm,h12',h23',h30',h02.symm,h13]
private lemma e8 {v0 v1 v2 v3 v4 v5 v6 v7:V}
  (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3) (h34:G.Adj v3 v4)
  (h45:G.Adj v4 v5) (h56:G.Adj v5 v6) (h67:G.Adj v6 v7) (h70:G.Adj v7 v0)
  (hnodup:([v0,v1,v2,v3,v4,v5,v6,v7]:List V).Nodup) :
  ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=8:=by
 simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
  List.nodup_nil,and_true,<- ne_eq] at hnodup
 rcases hnodup with
  ⟨⟨h01',h02,h03,h04,h05,h06,h07⟩,
     ⟨h12',h13,h14,h15,h16,h17⟩,
     ⟨h23',h24,h25,h26,h27⟩,
     ⟨h34',h35,h36,h37⟩,
     ⟨h45',h46,h47⟩,
     ⟨h56',h57⟩,
     h67'⟩
 let c:G.Walk v0 v0 :=
  Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34
   (Walk.cons h45 (Walk.cons h56 (Walk.cons h67 (Walk.cons h70 Walk.nil)))))))
 refine ⟨v0,c,?_,rfl⟩
 rw [Walk.isCycle_def]
 refine ⟨⟨?_⟩,by simp [c],?_⟩
 · simp [c,Walk.edges,
    h01',h01'.symm,h02,h02.symm,h03,h03.symm,h04,h04.symm,
    h05,h05.symm,h06,h06.symm,h07,h07.symm,
    h12',h13,h14,h15,h16,h17,
    h23',h24,h25,h26,h27,
    h34',h35,h36,h37,
    h45',h46,h47,h56',h57,h67']
 · simp [c,Walk.support,
    h01'.symm,h02.symm,h03.symm,h04.symm,h05.symm,h06.symm,h07.symm,
    h12',h13,h14,h15,h16,h17,
    h23',h24,h25,h26,h27,
    h34',h35,h36,h37,
    h45',h46,h47,h56',h57,h67']
private lemma eq_of_common_neighbors
  (hno4:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4)
  {x y w1 w2:V} (hxy:x≠y)
  (hx1:G.Adj x w1) (hy1:G.Adj y w1) (hx2:G.Adj x w2) (hy2:G.Adj y w2) :
  w1=w2:=by
 by_contra h12
 exact hno4 (e4 hx1 hy1.symm hy2 hx2.symm hxy h12)
private lemma exists_short_path {x y:V} (hxy:x≠y) (hd:G.edist x y<=3) :
  G.Adj x y \/
  (∃ w:V,G.Adj x w/\G.Adj w y) \/
  (∃ p q:V,G.Adj x p/\G.Adj p q/\G.Adj q y /\
   p≠x/\p≠y/\q≠x/\q≠y/\p≠q):=by
 have hne_top:G.edist x y≠⊤:=ne_top_of_le_ne_top (by simp) hd
 obtain ⟨W,hW⟩:=G.exists_walk_of_edist_ne_top hne_top
 have hlen:W.length<=3:=by
  have:(W.length:ℕ∞)<=(3:ℕ):=by simpa [hW] using hd
  exact Nat.cast_le.mp this
 cases W with
|nil=>exact (hxy rfl).elim
|@cons _ p _ h1 W1 =>
  cases W1 with
 |nil=>exact Or.inl h1
 |@cons _ q _ h2 W2 =>
   cases W2 with
  |nil=>exact Or.inr (Or.inl ⟨p,h1,h2⟩)
  |@cons _ r _ h3 W3 =>
    cases W3 with
   |nil =>
     by_cases hpy:p=y
     · subst hpy; exact Or.inl h1
     · by_cases hqx:q=x
       · subst hqx; exact Or.inl h3
       · exact Or.inr (Or.inr ⟨p,q,h1,h2,h3,h1.ne.symm,hpy,hqx,h3.ne,h2.ne⟩)
   |cons _ _ =>
     simp only [Walk.length_cons] at hlen
     omega
private lemma le_card_sdiff_add_card {α:Type*} [DecidableEq α] (s t:Finset α) :
  s.card<=(s \ t).card+t.card:=by
 calc s.card<=((s \ t) ∪ t).card:=Finset.card_le_card (fun a ha=>by
    by_cases h:a∈t
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  _<=(s \ t).card+t.card:=Finset.card_union_le _ _
private lemma exists_two_of_two_le_card {α:Type*} {s:Finset α} (h:2<=s.card) :
  ∃ a∈s,∃ b∈s,a≠b :=
 Finset.one_lt_card.mp (by omega)
private lemma star_of_pairwise_share_coord {α:Type*} [Nonempty α] (R:α->α->Prop)
  (h:∀ a1 b1 a2 b2,R a1 b1->R a2 b2->a1=a2\/b1=b2) :
  (∃ a0,∀ a b,R a b->a=a0)\/(∃ b0,∀ a b,R a b->b=b0):=by
 by_cases hex:∃ a1 b1 a2 b2,R a1 b1/\R a2 b2/\a1≠a2
 · obtain ⟨a1,b1,a2,b2,h1,h2,ha12⟩:=hex
   have hb12:b1=b2:=(h a1 b1 a2 b2 h1 h2).resolve_left ha12
   subst hb12
   refine Or.inr ⟨b1,fun a b hab=>?_⟩
   by_contra hbb
   have ha1:a=a1:=(h a b a1 b1 hab h1).resolve_right hbb
   have ha2:a=a2:=(h a b a2 b1 hab h2).resolve_right hbb
   exact ha12 (ha1.symm.trans ha2)
 · have hex':∀ a1 b1 a2 b2,R a1 b1->R a2 b2->a1=a2:=by
    intro a1 b1 a2 b2 h1 h2
    by_contra hne
    exact hex ⟨a1,b1,a2,b2,h1,h2,hne⟩
   by_cases hne:∃ a0 b0,R a0 b0
   · obtain ⟨a0,b0,h0⟩:=hne
     exact Or.inl ⟨a0,fun a b hab=>hex' a b a0 b0 hab h0⟩
   · exact Or.inl ⟨Classical.arbitrary α,fun a b hab=>(hne ⟨a,b,hab⟩).elim⟩
end Helpers
section Case1
variable {V:Type*} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
private lemma case1_all_edges_in_triangle
  [Nonempty V]
  (hdeg:∀ v:V,4<=G.degree v)
  (hdiam:∀ u v:V,G.edist u v<=3)
  (hno4:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4)
  (hno8:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=8)
  (htri:∀ u v:V,G.Adj u v->∃ t:V,G.Adj u t/\G.Adj v t) :
  False:=by
 let x:V:=Classical.arbitrary V
 have hx_card:4<=(nbh G x).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg x
 obtain ⟨y1,hy1_mem⟩:=Finset.card_pos.mp (by omega:0<(nbh G x).card)
 have hxy1:G.Adj x y1:=(mNb G x y1).mp hy1_mem
 obtain ⟨y1',hxy1',hy1y1'⟩:=htri x y1 hxy1
 have hcard_rem:2<=(nbh G x \ {y1,y1'}).card:=by
  have h1:=le_card_sdiff_add_card (nbh G x) {y1,y1'}
  have h2:({y1,y1'}:Finset V).card<=2:=Finset.card_le_two
  omega
 obtain ⟨y2,hy2_sdiff⟩:=Finset.card_pos.mp (by omega:0<(nbh G x \ {y1,y1'}).card)
 have hxy2:G.Adj x y2:=(mNb G x y2).mp (Finset.mem_sdiff.mp hy2_sdiff).1
 have hy2_ne:y2≠y1/\y2≠y1':=by simpa using (Finset.mem_sdiff.mp hy2_sdiff).2
 obtain ⟨y2',hxy2',hy2y2'⟩:=htri x y2 hxy2
 have hxy1_ne:x≠y1:=hxy1.ne
 have hxy1'_ne:x≠y1':=hxy1'.ne
 have hxy2_ne:x≠y2:=hxy2.ne
 have hxy2'_ne:x≠y2':=hxy2'.ne
 have hy1y1'_ne:y1≠y1':=hy1y1'.ne
 have hy2y2'_ne:y2≠y2':=hy2y2'.ne
 have hy2'_ne_y1:y2'≠y1:=by
  rintro rfl
  have:=eq_of_common_neighbors hno4 hxy1_ne hxy1' hy1y1' hxy2 hy2y2'.symm
  exact hy2_ne.2 this.symm
 have hy2'_ne_y1':y2'≠y1':=by
  rintro rfl
  have:=eq_of_common_neighbors hno4 hxy1'_ne hxy1 hy1y1'.symm hxy2 hy2y2'.symm
  exact hy2_ne.1 this.symm
 have outer_not_adj_x:∀ {y y' z:V},G.Adj x y->G.Adj x y'->G.Adj y y' ->
   G.Adj y z->z≠x->z≠y'->¬ G.Adj x z:=by
  intro y y' z hxy hxy' hyy' hyz hzx hzy' hxz
  exact hzy' (eq_of_common_neighbors hno4 hxy.ne hxz hyz hxy' hyy')
 have outer_only_nbr_in_Nx:∀ {y y' z y_other:V},G.Adj x y->G.Adj x y'->G.Adj y y' ->
   G.Adj y z->z≠x->z≠y'->G.Adj x y_other->G.Adj y_other z->y_other=y:=by
  intro y y' z y_other hxy hxy' hyy' hyz hzx hzy' hxo hoz
  exact eq_of_common_neighbors hno4 (Ne.symm hzx) hxo hoz.symm hxy hyz.symm
 have adj_outer_contra:∀ {u1 u2:V},
   G.Adj y1 u1->u1≠x->u1≠y1' ->
   G.Adj y2 u2->u2≠x->u2≠y2' ->
   G.Adj u1 u2->False:=by
  intro u1 u2 hy1u1 hu1x hu1y1' hy2u2 hu2x hu2y2' hu1u2
  obtain ⟨t,hu1t,hu2t⟩:=htri u1 u2 hu1u2
  have hu1_nx:¬ G.Adj x u1:=outer_not_adj_x hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1'
  have hu2_nx:¬ G.Adj x u2:=outer_not_adj_x hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2'
  have hu1_not_y2:¬ G.Adj y2 u1:=fun h =>
   hy2_ne.1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1' hxy2 h)
  have hu1_not_y1':¬ G.Adj y1' u1:=fun h =>
   hy1y1'_ne.symm (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1' hxy1' h)
  have hu1_not_y2':¬ G.Adj y2' u1:=fun h =>
   hy2'_ne_y1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1' hxy2' h)
  have hu2_not_y1:¬ G.Adj y1 u2:=fun h =>
   hy2_ne.1.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2' hxy1 h)
  have hu2_not_y1':¬ G.Adj y1' u2:=fun h =>
   hy2_ne.2.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2' hxy1' h)
  have hu2_not_y2':¬ G.Adj y2' u2:=fun h =>
   hy2y2'_ne.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2' hxy2' h)
  refine hno8 (e8 hxy1' hy1y1'.symm hy1u1 hu1t hu2t.symm
   hy2u2.symm hy2y2' hxy2'.symm ?_)
  have ht_x:t≠x:=fun h=>hu1_nx (h▸hu1t.symm)
  have ht_y1':t≠y1':=fun h=>hu1_not_y1' (h▸hu1t.symm)
  have ht_y1:t≠y1:=fun h=>hu2_not_y1 (h▸hu2t.symm)
  have ht_u1:t≠u1:=hu1t.ne.symm
  have ht_u2:t≠u2:=hu2t.ne.symm
  have ht_y2:t≠y2:=fun h=>hu1_not_y2 (h▸hu1t.symm)
  have ht_y2':t≠y2':=fun h=>hu2_not_y2' (h▸hu2t.symm)
  have hu1_y2:u1≠y2:=fun h=>hu1_nx (h▸hxy2)
  have hu1_y2':u1≠y2':=fun h=>hu1_nx (h▸hxy2')
  have hu2_y1:u2≠y1:=fun h=>hu2_nx (h▸hxy1)
  have hu2_y1':u2≠y1':=fun h=>hu2_nx (h▸hxy1')
  simp [hxy1'_ne,hxy1_ne,hu1x.symm,ht_x.symm,hu2x.symm,hxy2_ne,hxy2'_ne,
   hy1y1'_ne.symm,hu1y1'.symm,ht_y1'.symm,hu2_y1'.symm,hy2_ne.2.symm,hy2'_ne_y1'.symm,
   hy1u1.ne,ht_y1.symm,hu2_y1.symm,hy2_ne.1.symm,hy2'_ne_y1.symm,
   ht_u1.symm,hu1u2.ne,hu1_y2,hu1_y2',ht_u2,ht_y2,ht_y2',
   hy2u2.ne.symm,hu2y2',hy2y2'_ne]
 have hz1_card:2<=(nbh G y1 \ {x,y1'}).card:=by
  have h1:=le_card_sdiff_add_card (nbh G y1) {x,y1'}
  have h2:({x,y1'}:Finset V).card<=2:=Finset.card_le_two
  have h3:4<=(nbh G y1).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg y1
  omega
 obtain ⟨z1,hz1_sdiff⟩:=Finset.card_pos.mp (by omega:0<(nbh G y1 \ {x,y1'}).card)
 have hy1z1:G.Adj y1 z1:=(mNb G y1 z1).mp (Finset.mem_sdiff.mp hz1_sdiff).1
 have hz1_ne:z1≠x/\z1≠y1':=by simpa using (Finset.mem_sdiff.mp hz1_sdiff).2
 have hz2_card:2<=(nbh G y2 \ {x,y2'}).card:=by
  have h1:=le_card_sdiff_add_card (nbh G y2) {x,y2'}
  have h2:({x,y2'}:Finset V).card<=2:=Finset.card_le_two
  have h3:4<=(nbh G y2).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg y2
  omega
 obtain ⟨z2,hz2_sdiff⟩:=Finset.card_pos.mp (by omega:0<(nbh G y2 \ {x,y2'}).card)
 have hy2z2:G.Adj y2 z2:=(mNb G y2 z2).mp (Finset.mem_sdiff.mp hz2_sdiff).1
 have hz2_ne:z2≠x/\z2≠y2':=by simpa using (Finset.mem_sdiff.mp hz2_sdiff).2
 have hz1_nx:¬ G.Adj x z1:=outer_not_adj_x hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2
 have hz2_nx:¬ G.Adj x z2:=outer_not_adj_x hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2
 have hz1z2_ne:z1≠z2:=by
  rintro rfl
  exact hy2_ne.1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy2 hy2z2)
 have hz1_not_y2:¬ G.Adj y2 z1:=fun h =>
  hy2_ne.1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy2 h)
 have hz1_not_y1':¬ G.Adj y1' z1:=fun h =>
  hy1y1'_ne.symm (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy1' h)
 have hz1_not_y2':¬ G.Adj y2' z1:=fun h =>
  hy2'_ne_y1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy2' h)
 have hz2_not_y1:¬ G.Adj y1 z2:=fun h =>
  hy2_ne.1.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2 hxy1 h)
 have hz2_not_y1':¬ G.Adj y1' z2:=fun h =>
  hy2_ne.2.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2 hxy1' h)
 have hz2_not_y2':¬ G.Adj y2' z2:=fun h =>
  hy2y2'_ne.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2 hxy2' h)
 have hz1_y2:z1≠y2:=fun h=>hz1_nx (h▸hxy2)
 have hz1_y2':z1≠y2':=fun h=>hz1_nx (h▸hxy2')
 have hz2_y1:z2≠y1:=fun h=>hz2_nx (h▸hxy1)
 have hz2_y1':z2≠y1':=fun h=>hz2_nx (h▸hxy1')
 rcases exists_short_path hz1z2_ne (hdiam z1 z2) with h1|⟨w,hz1w,hwz2⟩ |
  ⟨p,q,hz1p,hpq,hqz2,hpz1,hpz2,hqz1,hqz2_ne,hpq_ne⟩
 · exact adj_outer_contra hy1z1 hz1_ne.1 hz1_ne.2 hy2z2 hz2_ne.1 hz2_ne.2 h1
 ·
   refine hno8 (e8 hxy1' hy1y1'.symm hy1z1 hz1w hwz2
    hy2z2.symm hy2y2' hxy2'.symm ?_)
   have hw_x:w≠x:=fun h=>hz1_nx (h▸hz1w.symm)
   have hw_y1':w≠y1':=fun h=>hz1_not_y1' (h▸hz1w.symm)
   have hw_y1:w≠y1:=fun h=>hz2_not_y1 (h▸hwz2)
   have hw_z1:w≠z1:=hz1w.ne.symm
   have hw_z2:w≠z2:=hwz2.ne
   have hw_y2:w≠y2:=fun h=>hz1_not_y2 (h▸hz1w.symm)
   have hw_y2':w≠y2':=fun h=>hz2_not_y2' (h▸hwz2)
   simp [hxy1'_ne,hxy1_ne,hz1_ne.1.symm,hw_x.symm,hz2_ne.1.symm,hxy2_ne,hxy2'_ne,
    hy1y1'_ne.symm,hz1_ne.2.symm,hw_y1'.symm,hz2_y1'.symm,hy2_ne.2.symm,hy2'_ne_y1'.symm,
    hy1z1.ne,hw_y1.symm,hz2_y1.symm,hy2_ne.1.symm,hy2'_ne_y1.symm,
    hw_z1.symm,hz1z2_ne,hz1_y2,hz1_y2',hw_z2,hw_y2,hw_y2',
    hy2z2.ne.symm,hz2_ne.2,hy2y2'_ne]
 ·
   by_cases hpy1:p=y1
   ·
     subst hpy1
     have hqx:q≠x:=fun h=>hz2_nx (h▸hqz2)
     have hqy1':q≠y1':=fun h=>hz2_not_y1' (h▸hqz2)
     exact adj_outer_contra hpq hqx hqy1' hy2z2 hz2_ne.1 hz2_ne.2 hqz2
   · by_cases hqy2:q=y2
     ·
       subst hqy2
       have hpx:p≠x:=fun h=>hz1_nx (h▸hz1p.symm)
       have hpy2':p≠y2':=fun h=>hz1_not_y2' (h▸hz1p.symm)
       exact adj_outer_contra hy1z1 hz1_ne.1 hz1_ne.2 hpq.symm hpx hpy2' hz1p
     ·
       refine hno8 (e8 hxy1' hy1y1'.symm hy1z1 hz1p hpq hqz2
        hy2z2.symm hxy2.symm ?_)
       have hp_x:p≠x:=fun h=>hz1_nx (h▸hz1p.symm)
       have hp_y1':p≠y1':=fun h=>hz1_not_y1' (h▸hz1p.symm)
       have hp_y2:p≠y2:=fun h=>hz1_not_y2 (h▸hz1p.symm)
       have hq_x:q≠x:=fun h=>hz2_nx (h▸hqz2)
       have hq_y1':q≠y1':=fun h=>hz2_not_y1' (h▸hqz2)
       have hq_y1:q≠y1:=fun h=>hz2_not_y1 (h▸hqz2)
       simp [hxy1'_ne,hxy1_ne,hz1_ne.1.symm,hp_x.symm,hq_x.symm,hz2_ne.1.symm,hxy2_ne,
        hy1y1'_ne.symm,hz1_ne.2.symm,hp_y1'.symm,hq_y1'.symm,hz2_y1'.symm,hy2_ne.2.symm,
        hy1z1.ne,Ne.symm hpy1,hq_y1.symm,hz2_y1.symm,hy2_ne.1.symm,
        hpz1.symm,hqz1.symm,hz1z2_ne,hz1_y2,
        hpq_ne,hpz2,hp_y2,hqz2_ne,hqy2,hy2z2.ne.symm]
end Case1
section Case2
variable {V:Type*} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
private lemma case2_oriented
  (hdiam:∀ x y:V,G.edist x y<=3)
  (hno4:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4)
  (hno8:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=8)
  {u v:V} (huv:G.Adj u v)
  (hdu:3<=G.degree u) (hdv:3<=G.degree v)
  (hdegA:∀ x:V,G.Adj u x->x≠v->3<=G.degree x)
  (hdegB:∀ x:V,G.Adj v x->x≠u->3<=G.degree x)
  (hnotri:∀ t:V,¬ (G.Adj u t/\G.Adj v t))
  (bstar:V) (hbstar_B:bstar∈nbh G v \ {u})
  (hbstar_all:∀ a∈nbh G u \ {v},∀ b∈nbh G v \ {u},
   ∀ z:V,z∈nbh G a \ insert u (nbh G u \ {v}) ->
               z∈nbh G b \ insert v (nbh G v \ {u}) ->
               b=bstar) :
  False:=by
 set A:Finset V:=nbh G u \ {v}
 set B:Finset V:=nbh G v \ {u}
 have huv_ne:u≠v:=huv.ne
 have hA_card:2<=A.card:=by
  have h1:(nbh G u).card<=A.card+({v}:Finset V).card :=
   le_card_sdiff_add_card (nbh G u) {v}
  have h2:3<=(nbh G u).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdu
  simp only [Finset.card_singleton] at h1
  omega
 have hB_card:2<=B.card:=by
  have h1:(nbh G v).card<=B.card+({u}:Finset V).card :=
   le_card_sdiff_add_card (nbh G v) {u}
  have h2:3<=(nbh G v).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdv
  simp only [Finset.card_singleton] at h1
  omega
 have mem_A:∀ {a},a∈A <-> G.Adj u a/\a≠v:=by intro a; simp [A,mNb]
 have mem_B:∀ {b},b∈B <-> G.Adj v b/\b≠u:=by intro b; simp [B,mNb]
 have u_not_A:u∉A:=fun h=>(mem_A.mp h).1.ne rfl
 have v_not_A:v∉A:=fun h=>(mem_A.mp h).2 rfl
 have u_not_B:u∉B:=fun h=>(mem_B.mp h).2 rfl
 have v_not_B:v∉B:=fun h=>(mem_B.mp h).1.ne rfl
 have AB_disj:∀ {x},x∈A->x∉B:=fun hxA hxB =>
  hnotri _ ⟨(mem_A.mp hxA).1,(mem_B.mp hxB).1⟩
 have no_edge_AB:∀ {a b},a∈A->b∈B->¬ G.Adj a b:=by
  intro a b ha hb hab
  have hau:G.Adj u a:=(mem_A.mp ha).1
  have hbv:G.Adj v b:=(mem_B.mp hb).1
  have hub:u≠b:=fun h=>u_not_B (h▸hb)
  have hva:v≠a:=fun h=>v_not_A (h▸ha)
  exact hno4 (e4 hau hab hbv.symm huv.symm hub hva.symm)
 let ChA:V->Finset V:=fun a=>nbh G a \ insert u A
 let ChB:V->Finset V:=fun b=>nbh G b \ insert v B
 have hChB_card_nopar:∀ {b},b∈B->(∀ b'∈B,¬ G.Adj b b')->2<=(ChB b).card:=by
  intro b hb hnopar
  have hsub:nbh G b⊆ChB b ∪ {v}:=by
   intro z hz
   by_cases hzv:z=v
   · exact Finset.mem_union_right _ (by simp [hzv])
   · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,?_⟩)
     intro hz_in
     rcases Finset.mem_insert.mp hz_in with rfl|hzB
     · exact hzv rfl
     · exact hnopar z hzB ((mNb G b z).mp hz)
  have hdeg_b:3<=(nbh G b).card:=by
   simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    hdegB b (mem_B.mp hb).1 (mem_B.mp hb).2
  have hc1:=Finset.card_le_card hsub
  have hc2:=Finset.card_union_le (ChB b) {v}
  simp only [Finset.card_singleton] at hc2
  omega
 have hChB_pos:∀ {b},b∈B->0<(ChB b).card:=by
  intro b hb
  have hpar_le:(nbh G b ∩ B).card<=1:=by
   refine Finset.card_le_one.mpr ?_
   intro b1 hb1 b2 hb2
   simp only [Finset.mem_inter,mNb] at hb1 hb2
   exact eq_of_common_neighbors hno4 (mem_B.mp hb).1.ne (mem_B.mp hb1.2).1 hb1.1
    (mem_B.mp hb2.2).1 hb2.1
  have hsub:nbh G b⊆ChB b ∪ insert v (nbh G b ∩ B):=by
   intro z hz
   by_cases hzB:z∈insert v B
   · refine Finset.mem_union_right _ ?_
     rcases Finset.mem_insert.mp hzB with rfl|hzB'
     · exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz,hzB'⟩)
   · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hzB⟩)
  have h3:3<=(nbh G b).card:=by
   simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    hdegB b (mem_B.mp hb).1 (mem_B.mp hb).2
  have hc1:=Finset.card_le_card hsub
  have hc2:=Finset.card_union_le (ChB b) (insert v (nbh G b ∩ B))
  have hc3:=Finset.card_insert_le v (nbh G b ∩ B)
  omega
 have chA_props:∀ {a x},a∈A->x∈ChA a ->
   G.Adj a x/\x≠u/\x≠v/\x∉A/\x∉B/\¬ G.Adj u x/\¬ G.Adj v x:=by
  intro a x ha hx
  have hax:G.Adj a x:=(mNb G a x).mp (Finset.mem_sdiff.mp hx).1
  have hnot:x≠u/\x∉A:=by simpa using (Finset.mem_sdiff.mp hx).2
  have hxv:x≠v:=fun h=>hnotri a ⟨(mem_A.mp ha).1,h▸hax.symm⟩
  have hxB:x∉B:=fun h=>no_edge_AB ha h hax
  have hux:¬ G.Adj u x:=fun h=>hnot.2 (mem_A.mpr ⟨h,hxv⟩)
  have hvx:¬ G.Adj v x:=fun h=>hxB (mem_B.mpr ⟨h,hnot.1⟩)
  exact ⟨hax,hnot.1,hxv,hnot.2,hxB,hux,hvx⟩
 have chB_props:∀ {b y},b∈B->y∈ChB b ->
   G.Adj b y/\y≠u/\y≠v/\y∉A/\y∉B/\¬ G.Adj u y/\¬ G.Adj v y:=by
  intro b y hb hy
  have hby:G.Adj b y:=(mNb G b y).mp (Finset.mem_sdiff.mp hy).1
  have hnot:y≠v/\y∉B:=by simpa using (Finset.mem_sdiff.mp hy).2
  have hyu:y≠u:=fun h=>hnotri b ⟨h▸hby.symm,(mem_B.mp hb).1⟩
  have hyA:y∉A:=fun h=>no_edge_AB h hb hby.symm
  have huy:¬ G.Adj u y:=fun h=>hyA (mem_A.mpr ⟨h,hnot.1⟩)
  have hvy:¬ G.Adj v y:=fun h=>hnot.2 (mem_B.mpr ⟨h,hyu⟩)
  exact ⟨hby,hyu,hnot.1,hyA,hnot.2,huy,hvy⟩
 have chA_unique:∀ {a1 a2 x},a1∈A->a2∈A->x∈ChA a1->G.Adj a2 x->a1=a2:=by
  intro a1 a2 x ha1 ha2 hx1 ha2x
  have hp:=chA_props ha1 hx1
  exact eq_of_common_neighbors hno4 hp.2.1.symm (mem_A.mp ha1).1 hp.1.symm
   (mem_A.mp ha2).1 ha2x.symm
 have chB_unique:∀ {b1 b2 y},b1∈B->b2∈B->y∈ChB b1->G.Adj b2 y->b1=b2:=by
  intro b1 b2 y hb1 hb2 hy1 hb2y
  have hp:=chB_props hb1 hy1
  exact eq_of_common_neighbors hno4 hp.2.2.1.symm (mem_B.mp hb1).1 hp.1.symm
   (mem_B.mp hb2).1 hb2y.symm
 have hbstar_par_le:(nbh G bstar ∩ B).card<=1:=by
  refine Finset.card_le_one.mpr ?_
  intro b1 hb1 b2 hb2
  simp only [Finset.mem_inter,mNb] at hb1 hb2
  exact eq_of_common_neighbors hno4 (mem_B.mp hbstar_B).1.ne (mem_B.mp hb1.2).1 hb1.1
   (mem_B.mp hb2.2).1 hb2.1
 have hb_rem_pos:0<(B \ insert bstar (nbh G bstar ∩ B)).card:=by
  by_contra hzero
  have hcard0:(B \ insert bstar (nbh G bstar ∩ B)).card=0:=by omega
  have hempty:B \ insert bstar (nbh G bstar ∩ B)=∅ :=
   Finset.card_eq_zero.mp hcard0
  have hsub:B⊆insert bstar (nbh G bstar ∩ B):=by
   intro x hx
   by_contra hxout
   have hxmem:x∈B \ insert bstar (nbh G bstar ∩ B) :=
    Finset.mem_sdiff.mpr ⟨hx,hxout⟩
   rw [hempty] at hxmem
   simp at hxmem
  have hB_le:B.card<=2:=by
   have h1:=Finset.card_le_card hsub
   have h2:=Finset.card_insert_le bstar (nbh G bstar ∩ B)
   omega
  have hB_eq:B.card=2:=by omega
  have hpartner:(nbh G bstar ∩ B).Nonempty:=by
   by_contra hem
   rw [Finset.not_nonempty_iff_eq_empty] at hem
   have hsub1:B⊆{bstar}:=by simpa [hem] using hsub
   have hle1:B.card<=1:=by simpa using Finset.card_le_card hsub1
   omega
  obtain ⟨b,hb_inter⟩:=hpartner
  have hb_Bpair:b∈B:=(Finset.mem_inter.mp hb_inter).2
  have hbs:G.Adj bstar b :=
   (mNb G bstar b).mp (Finset.mem_inter.mp hb_inter).1
  have hb_ne:b≠bstar:=hbs.ne.symm
  have y_not_s:∀ {y},y∈ChB b->¬ G.Adj bstar y:=by
   intro y hy hsy
   have hp:=chB_props hb_Bpair hy
   exact hno4 (e4 (mem_B.mp hbstar_B).1 hsy hp.1.symm
    (mem_B.mp hb_Bpair).1.symm hp.2.2.1.symm hb_ne.symm)
  have y_not_A:∀ {y a},y∈ChB b->a∈A->¬ G.Adj a y:=by
   intro y a hy ha hay
   have hp:=chB_props hb_Bpair hy
   have hy_chA:y∈ChA a :=
    Finset.mem_sdiff.mpr ⟨(mNb G a y).mpr hay,by simp [hp.2.1,hp.2.2.2.1]⟩
   exact hb_ne (hbstar_all a ha b hb_Bpair y hy_chA hy)
  have len3_false:∀ {y a p q},y∈ChB b->a∈A ->
    G.Adj y p->G.Adj p q->G.Adj q a ->
    p≠y->p≠a->q≠y->q≠a->p≠q->False:=by
   intro y a p q hy ha hyp hpq hqa hpy hpa hqy hqa_ne hpq_ne
   have hp:=chB_props hb_Bpair hy
   have hqu:q≠u:=by
    intro h
    have hpu:G.Adj u p:=h▸hpq.symm
    have hpv:p≠v:=fun hv=>hp.2.2.2.2.2.2 (hv▸hyp.symm)
    exact y_not_A hy (mem_A.mpr ⟨hpu,hpv⟩) hyp.symm
   have hqv:q≠v:=fun h =>
    AB_disj ha (mem_B.mpr ⟨h▸hqa,(mem_A.mp ha).1.ne.symm⟩)
   have hqs:q≠bstar:=fun h=>no_edge_AB ha hbstar_B (h▸hqa.symm)
   have hqb:q≠b:=fun h=>no_edge_AB ha hb_Bpair (h▸hqa.symm)
   have hpu_ne:p≠u:=fun h=>hp.2.2.2.2.2.1 (h▸hyp.symm)
   have hpv_ne:p≠v:=fun h=>hp.2.2.2.2.2.2 (h▸hyp.symm)
   have hps:p≠bstar:=fun h=>y_not_s hy (h▸hyp.symm)
   have hpb:p≠b:=by
    intro h
    have hbq:G.Adj b q:=h▸hpq
    by_cases hqA:q∈A
    · exact no_edge_AB hqA hb_Bpair hbq.symm
    · have hqCh:q∈ChA a:=by
       refine Finset.mem_sdiff.mpr ⟨(mNb G a q).mpr hqa.symm,?_⟩
       intro hin
       rcases Finset.mem_insert.mp hin with rfl|hqA'
       · exact hqu rfl
       · exact hqA hqA'
      have hqChB:q∈ChB b:=by
       refine Finset.mem_sdiff.mpr ⟨(mNb G b q).mpr hbq,?_⟩
       intro hin
       rcases Finset.mem_insert.mp hin with rfl|hqB
       · exact (chA_props ha hqCh).2.2.1 rfl
       · exact no_edge_AB ha hqB (chA_props ha hqCh).1
      exact hb_ne (hbstar_all a ha b hb_Bpair q hqCh hqChB)
   have hyu:y≠u:=hp.2.1
   have hyv:y≠v:=hp.2.2.1
   have hya:y≠a:=fun h=>hp.2.2.2.1 (h▸ha)
   have hys:y≠bstar:=fun h=>hp.2.2.2.2.1 (h▸hbstar_B)
   have hyb:y≠b:=hp.1.ne.symm
   have hau:G.Adj a u:=(mem_A.mp ha).1.symm
   have huv':G.Adj u v:=huv
   have hvs:G.Adj v bstar:=(mem_B.mp hbstar_B).1
   have hby:G.Adj b y:=hp.1
   refine hno8 (e8 hyp hpq hqa hau huv' hvs hbs hby ?_)
   simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
   refine ⟨⟨hpy.symm,hqy.symm,hya,hyu,hyv,hys,hyb⟩,
    ⟨hpq_ne,hpa,hpu_ne,hpv_ne,hps,hpb⟩,
    ⟨hqa_ne,hqu,hqv,hqs,hqb⟩,
    ⟨hau.ne,(mem_A.mp ha).2,fun h=>AB_disj ha (h▸hbstar_B),
     fun h=>AB_disj ha (h▸hb_Bpair)⟩,
    ⟨huv_ne,(mem_B.mp hbstar_B).2.symm,(mem_B.mp hb_Bpair).2.symm⟩,
    ⟨hvs.ne,(mem_B.mp hb_Bpair).1.ne⟩,hbs.ne⟩
  have common:∀ {y a},y∈ChB b->a∈A ->
    ∃ w,G.Adj y w/\G.Adj a w/\w≠u/\w≠v/\w∉A/\w∉B:=by
   intro y a hy ha
   have hy_ne_a:y≠a:=fun h=>(chB_props hb_Bpair hy).2.2.2.1 (h▸ha)
   rcases exists_short_path hy_ne_a (hdiam y a) with h1|⟨w,hyw,hwa⟩ |
    ⟨p,q,hyp,hpq,hqa,hpy,hpa,hqy,hqa_ne,hpq_ne⟩
   · exact (y_not_A hy ha h1.symm).elim
   · refine ⟨w,hyw,hwa.symm,?_,?_,?_,?_⟩
     · rintro rfl; exact (chB_props hb_Bpair hy).2.2.2.2.2.1 hyw.symm
     · rintro rfl; exact (chB_props hb_Bpair hy).2.2.2.2.2.2 hyw.symm
     · intro hwA; exact y_not_A hy hwA hyw.symm
     · intro hwB; exact no_edge_AB ha hwB hwa.symm
   · exact (len3_false hy ha hyp hpq hqa hpy hpa hqy hqa_ne hpq_ne).elim
  by_cases htwo:2<=(ChB b).card
  · obtain ⟨y1,hy1,y2,hy2,hy12⟩:=exists_two_of_two_le_card htwo
    obtain ⟨a1,ha1,a2,ha2,ha12⟩:=exists_two_of_two_le_card hA_card
    obtain ⟨w1,hy1w1,ha1w1,hw1u,hw1v,hw1A,hw1B⟩:=common hy1 ha1
    obtain ⟨w2,hy2w2,ha2w2,hw2u,hw2v,hw2A,hw2B⟩:=common hy2 ha2
    have hw12:w1≠w2:=by
     intro h
     exact hno4 (e4 (chB_props hb_Bpair hy1).1.symm
      (chB_props hb_Bpair hy2).1 (h.symm▸hy2w2) hy1w1.symm hy12
      (fun hwb=>hw1B (hwb▸hb_Bpair)))
    have hy1a2:y1≠a2:=fun h=>(chB_props hb_Bpair hy1).2.2.2.1 (h▸ha2)
    have hy1w2:y1≠w2:=fun h=>y_not_A hy1 ha2 (h▸ha2w2)
    have hy2a1:y2≠a1:=fun h=>(chB_props hb_Bpair hy2).2.2.2.1 (h▸ha1)
    have hy2w1:y2≠w1:=fun h=>y_not_A hy2 ha1 (h▸ha1w1)
    have ha1b:a1≠b:=fun h=>AB_disj ha1 (h▸hb_Bpair)
    have ha2b:a2≠b:=fun h=>AB_disj ha2 (h▸hb_Bpair)
    have ha1y1:a1≠y1:=fun h=>(chB_props hb_Bpair hy1).2.2.2.1 (h▸ha1)
    have ha2y2:a2≠y2:=fun h=>(chB_props hb_Bpair hy2).2.2.2.1 (h▸ha2)
    have hy1u:y1≠u:=(chB_props hb_Bpair hy1).2.1
    have hy1b:y1≠b:=(chB_props hb_Bpair hy1).1.ne.symm
    have hy2u:y2≠u:=(chB_props hb_Bpair hy2).2.1
    have hy2b:y2≠b:=(chB_props hb_Bpair hy2).1.ne.symm
    have hw1a1:w1≠a1:=fun h=>hw1A (h▸ha1)
    have hw1a2:w1≠a2:=fun h=>hw1A (h▸ha2)
    have hw1b:w1≠b:=fun h=>hw1B (h▸hb_Bpair)
    have hw2a1:w2≠a1:=fun h=>hw2A (h.symm▸ha1)
    have hw2b:w2≠b:=fun h=>hw2B (h▸hb_Bpair)
    refine hno8 (e8 hy1w1 ha1w1.symm (mem_A.mp ha1).1.symm
     (mem_A.mp ha2).1 ha2w2 hy2w2.symm (chB_props hb_Bpair hy2).1.symm
     (chB_props hb_Bpair hy1).1 ?_)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
     List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
    refine ⟨⟨hy1w1.ne,ha1y1.symm,hy1u,hy1a2,hy1w2,hy12,hy1b⟩,
     ⟨hw1a1,hw1u,hw1a2,hw12,hy2w1.symm,hw1b⟩,
     ⟨(mem_A.mp ha1).1.ne.symm,ha12,hw2a1.symm,hy2a1.symm,ha1b⟩,
     ⟨(mem_A.mp ha2).1.ne,hw2u.symm,hy2u.symm,(mem_B.mp hb_Bpair).2.symm⟩,
     ⟨ha2w2.ne,ha2y2,ha2b⟩,
     ⟨hy2w2.ne.symm,hw2b⟩,hy2b⟩
  · have hone:(ChB b).card=1:=by
     have hpos:=hChB_pos hb_Bpair
     omega
    obtain ⟨y,hy⟩:=Finset.card_pos.mp (hChB_pos hb_Bpair)
    have hy_only:∀ y'∈ChB b,y'=y:=by
     intro y' hy'
     by_contra hne
     have hcard:=Finset.card_erase_add_one hy
     rw [Finset.erase_eq,hone] at hcard
     have hy_out:y'∈ChB b \ {y} :=
      Finset.mem_sdiff.mpr ⟨hy',by simpa using hne⟩
     have hempty:ChB b \ {y}=∅:=Finset.card_eq_zero.mp (by omega)
     rw [hempty] at hy_out
     simp at hy_out
    have hNb:∀ {z},G.Adj b z->z=v\/z=bstar\/z=y:=by
     intro z hz
     by_cases hzv:z=v
     · exact Or.inl hzv
     · by_cases hzB:z∈B
       · have hpar_le:(nbh G b ∩ B).card<=1:=by
          refine Finset.card_le_one.mpr ?_
          intro c1 hc1 c2 hc2
          simp only [Finset.mem_inter,mNb] at hc1 hc2
          exact eq_of_common_neighbors hno4 (mem_B.mp hb_Bpair).1.ne
           (mem_B.mp hc1.2).1 hc1.1 (mem_B.mp hc2.2).1 hc2.1
         have hz_inter:z∈nbh G b ∩ B :=
          Finset.mem_inter.mpr ⟨(mNb G b z).mpr hz,hzB⟩
         have hs_inter:bstar∈nbh G b ∩ B :=
          Finset.mem_inter.mpr ⟨(mNb G b bstar).mpr hbs.symm,hbstar_B⟩
         exact Or.inr (Or.inl ((Finset.card_le_one.mp hpar_le) z hz_inter bstar hs_inter))
       · have hzch:z∈ChB b:=by
          refine Finset.mem_sdiff.mpr ⟨(mNb G b z).mpr hz,?_⟩
          intro hin
          rcases Finset.mem_insert.mp hin with rfl|hzB'
          · exact hzv rfl
          · exact hzB hzB'
         exact Or.inr (Or.inr (hy_only z hzch))
    by_cases hpartner:∃ a∈A,(nbh G a ∩ A).Nonempty
    · obtain ⟨a1,ha1_and⟩:=hpartner
      obtain ⟨ha1,hneA⟩:=ha1_and
      obtain ⟨ap,hap⟩:=hneA
      have hapA:ap∈A:=(Finset.mem_inter.mp hap).2
      have ha1ap:G.Adj a1 ap :=
       (mNb G a1 ap).mp (Finset.mem_inter.mp hap).1
      obtain ⟨w1,hy1w1,ha1w1,hw1u,hw1v,hw1A,hw1B⟩:=common hy ha1
      have hyP:=chB_props hb_Bpair hy
      have ha1u:a1≠u:=(mem_A.mp ha1).1.ne.symm
      have ha1v:a1≠v:=(mem_A.mp ha1).2
      have ha1s:a1≠bstar:=fun h=>AB_disj ha1 (h▸hbstar_B)
      have ha1b:a1≠b:=fun h=>AB_disj ha1 (h▸hb_Bpair)
      have ha1y:a1≠y:=fun h=>hyP.2.2.2.1 (h▸ha1)
      have ha1w:a1≠w1:=fun h=>hw1A (h▸ha1)
      have hapu:ap≠u:=(mem_A.mp hapA).1.ne.symm
      have hapv:ap≠v:=(mem_A.mp hapA).2
      have haps:ap≠bstar:=fun h=>AB_disj hapA (h▸hbstar_B)
      have hapb:ap≠b:=fun h=>AB_disj hapA (h▸hb_Bpair)
      have hapy:ap≠y:=fun h=>hyP.2.2.2.1 (h.symm▸hapA)
      have hapw:ap≠w1:=fun h=>hw1A (h▸hapA)
      have hus:u≠bstar:=(mem_B.mp hbstar_B).2.symm
      have hub:u≠b:=(mem_B.mp hb_Bpair).2.symm
      have huy:u≠y:=hyP.2.1.symm
      have huw:u≠w1:=hw1u.symm
      have hvs:v≠bstar:=(mem_B.mp hbstar_B).1.ne
      have hvb:v≠b:=(mem_B.mp hb_Bpair).1.ne
      have hvy:v≠y:=hyP.2.2.1.symm
      have hvw:v≠w1:=hw1v.symm
      have hsy:bstar≠y:=fun h=>hyP.2.2.2.2.1 (h▸hbstar_B)
      have hsw:bstar≠w1:=fun h=>hw1B (h▸hbstar_B)
      have hbw:b≠w1:=fun h=>hw1B (h▸hb_Bpair)
      refine hno8 (e8 ha1ap (mem_A.mp hapA).1.symm huv
       (mem_B.mp hbstar_B).1 hbs hyP.1 hy1w1 ha1w1.symm ?_)
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
       List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
      exact ⟨⟨ha1ap.ne,ha1u,ha1v,ha1s,ha1b,ha1y,ha1w⟩,
       ⟨hapu,hapv,haps,hapb,hapy,hapw⟩,
       ⟨huv.ne,hus,hub,huy,huw⟩,
       ⟨hvs,hvb,hvy,hvw⟩,
       ⟨hbs.ne,hsy,hsw⟩,
       ⟨hyP.1.ne,hbw⟩,hy1w1.ne⟩
    ·
      obtain ⟨a1,ha1,a2,ha2,ha12⟩:=exists_two_of_two_le_card hA_card
      obtain ⟨w1,hy1w1,ha1w1,hw1u,hw1v,hw1A,hw1B⟩:=common hy ha1
      obtain ⟨w2,hy2w2,ha2w2,hw2u,hw2v,hw2A,hw2B⟩:=common hy ha2
      have hw12:w1≠w2:=by
       intro h
       exact hno4 (e4 (mem_A.mp ha1).1.symm (mem_A.mp ha2).1
        (h.symm▸ha2w2) ha1w1.symm ha12 hw1u.symm)
      have hx_pos:0<(ChA a1 \ {w1}).card:=by
       have hempty:nbh G a1 ∩ A=∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (fun h=>hpartner ⟨a1,ha1,h⟩)
       have hau:G.Adj u a1:=(mem_A.mp ha1).1
       have hsub:nbh G a1⊆ChA a1 ∪ insert u (nbh G a1 ∩ A):=by
        intro z hz
        by_cases hzA:z∈insert u A
        · refine Finset.mem_union_right _ ?_
          rcases Finset.mem_insert.mp hzA with rfl|hzA'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz,hzA'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hzA⟩)
       have h3:3<=(nbh G a1).card:=by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using
         hdegA a1 hau (mem_A.mp ha1).2
       have h0:(nbh G a1 ∩ A).card=0:=by simp [hempty]
       have hc1:=Finset.card_le_card hsub
       have hc2:=Finset.card_union_le (ChA a1) (insert u (nbh G a1 ∩ A))
       have hc3:=Finset.card_insert_le u (nbh G a1 ∩ A)
       have h2:2<=(ChA a1).card:=by omega
       have h1:=le_card_sdiff_add_card (ChA a1) {w1}
       simp only [Finset.card_singleton] at h1
       omega
      obtain ⟨x,hxmem⟩:=Finset.card_pos.mp hx_pos
      have hx:x∈ChA a1:=(Finset.mem_sdiff.mp hxmem).1
      have hx_w1:x≠w1:=fun h=>(Finset.mem_sdiff.mp hxmem).2 (by simp [h])
      have hxP:=chA_props ha1 hx
      have hyP:=chB_props hb_Bpair hy
      have hxy:x≠y:=fun h=>y_not_A hy ha1 (h▸hxP.1)
      have hx_w2:x≠w2:=by
       intro h
       exact hno4 (e4 ha1w1 hy1w1.symm (h.symm▸hy2w2) hxP.1.symm
        (fun h'=>hyP.2.2.2.1 (h'▸ha1)) hx_w1.symm)
      have ha1u:a1≠u:=(mem_A.mp ha1).1.ne.symm
      have ha1v:a1≠v:=(mem_A.mp ha1).2
      have ha1s:a1≠bstar:=fun h=>AB_disj ha1 (h▸hbstar_B)
      have ha1b:a1≠b:=fun h=>AB_disj ha1 (h▸hb_Bpair)
      have ha1y:a1≠y:=fun h=>hyP.2.2.2.1 (h▸ha1)
      have ha1nw1:a1≠w1:=fun h=>hw1A (h▸ha1)
      have ha1w2:a1≠w2:=fun h=>hw2A (h▸ha1)
      have ha1x:a1≠x:=hxP.1.ne
      have hus:u≠bstar:=(mem_B.mp hbstar_B).2.symm
      have hub:u≠b:=(mem_B.mp hb_Bpair).2.symm
      have huy:u≠y:=hyP.2.1.symm
      have hux:u≠x:=hxP.2.1.symm
      have huw1:u≠w1:=hw1u.symm
      have huw2:u≠w2:=hw2u.symm
      have hua2:u≠a2:=(mem_A.mp ha2).1.ne
      have hvs:v≠bstar:=(mem_B.mp hbstar_B).1.ne
      have hvb:v≠b:=(mem_B.mp hb_Bpair).1.ne
      have hvy:v≠y:=hyP.2.2.1.symm
      have hvx:v≠x:=hxP.2.2.1.symm
      have hvw1:v≠w1:=hw1v.symm
      have hsb:bstar≠b:=hbs.ne
      have hsy:bstar≠y:=fun h=>hyP.2.2.2.2.1 (h▸hbstar_B)
      have hsx:bstar≠x:=fun h=>hxP.2.2.2.2.1 (h▸hbstar_B)
      have hsw1:bstar≠w1:=fun h=>hw1B (h▸hbstar_B)
      have hsw2:bstar≠w2:=fun h=>hw2B (h▸hbstar_B)
      have hsa2:bstar≠a2:=fun h=>AB_disj ha2 (h▸hbstar_B)
      have hby:b≠y:=hyP.1.ne
      have hbx:b≠x:=fun h=>hxP.2.2.2.2.1 (h▸hb_Bpair)
      have hbw1:b≠w1:=fun h=>hw1B (h▸hb_Bpair)
      have hbw2:b≠w2:=fun h=>hw2B (h▸hb_Bpair)
      have hba2:b≠a2:=fun h=>AB_disj ha2 (h▸hb_Bpair)
      have hyw1:y≠w1:=hy1w1.ne
      have hyw2:y≠w2:=hy2w2.ne
      have hya2:y≠a2:=fun h=>hyP.2.2.2.1 (h▸ha2)
      have hyx:y≠x:=hxy.symm
      have hx_a2:x≠a2:=fun h=>hxP.2.2.2.1 (h▸ha2)
      have hw2a2:w2≠a2:=ha2w2.ne.symm
      have c4_xv:G.Adj x v->False:=by
       intro hxv
       exact hno4 (e4 (mem_A.mp ha1).1 hxP.1 hxv huv.symm
        hux ha1v)
      have c4_xy:G.Adj x y->False:=by
       intro hxy'
       exact hno4 (e4 hxP.1 hxy' hy1w1 ha1w1.symm ha1y hx_w1)
      have c8_xw1:G.Adj x w1->False:=by
       intro hxw
       refine hno8 (e8 (mem_A.mp ha1).1 hxP.1 hxw hy1w1.symm
        hyP.1.symm hbs.symm (mem_B.mp hbstar_B).1.symm huv.symm ?_)
       simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
       exact ⟨⟨ha1u.symm,hux,huw1,huy,hub,hus,huv.ne⟩,
        ⟨ha1x,ha1nw1,ha1y,ha1b,ha1s,ha1v⟩,
        ⟨hxw.ne,hxy,hbx.symm,hsx.symm,hvx.symm⟩,
        ⟨hyw1.symm,hbw1.symm,hsw1.symm,hvw1.symm⟩,
        ⟨hby.symm,hsy.symm,hvy.symm⟩,
        ⟨hsb.symm,hvb.symm⟩,hvs.symm⟩
      have c8_xs:G.Adj x bstar->False:=by
       intro hxs
       refine hno8 (e8 (mem_A.mp ha1).1 hxP.1 hxs hbs hyP.1 hy2w2
        ha2w2.symm (mem_A.mp ha2).1.symm ?_)
       simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
       exact ⟨⟨ha1u.symm,hux,hus,hub,huy,huw2,hua2⟩,
        ⟨ha1x,ha1s,ha1b,ha1y,ha1w2,ha12⟩,
        ⟨hxs.ne,hbx.symm,hxy,hx_w2,hx_a2⟩,
        ⟨hsb,hsy,hsw2,hsa2⟩,
        ⟨hby,hbw2,hba2⟩,
        ⟨hyw2,hya2⟩,hw2a2⟩
      have hxb:x≠b:=hbx.symm
      rcases exists_short_path hxb (hdiam x b) with hdir|⟨p,hxp,hpb⟩ |
       ⟨p,q,hxp,hpq,hqb,hpx,hpb_ne,hqx,hqb_ne,hpqne⟩
      · have hxB:x∈ChB b:=by
         refine Finset.mem_sdiff.mpr ⟨(mNb G b x).mpr hdir.symm,?_⟩
         intro hin
         rcases Finset.mem_insert.mp hin with rfl|hxB'
         · exact hvx rfl
         · exact hxP.2.2.2.2.1 hxB'
        exact hb_ne (hbstar_all a1 ha1 b hb_Bpair x hx hxB)
      · rcases hNb hpb.symm with hpv|hps|hpy
        · exact c4_xv (hpv▸hxp)
        · exact c8_xs (hps▸hxp)
        · exact c4_xy (hpy▸hxp)
      · rcases hNb hqb.symm with hqv|hqs|hqy
        · by_cases hps:p=bstar
          · exact c8_xs (hps▸hxp)
          · by_cases hpw1:p=w1
            · exact c8_xw1 (hpw1▸hxp)
            · refine hno8 (e8 hxP.1 hxp (hqv▸hpq)
               (mem_B.mp hbstar_B).1 hbs hyP.1 hy1w1 ha1w1.symm ?_)
              simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
               List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
              exact ⟨⟨ha1x,(fun h=>hnotri a1 ⟨(mem_A.mp ha1).1,
                 (h.symm▸(hqv▸hpq)).symm⟩),ha1v,ha1s,ha1b,ha1y,ha1nw1⟩,
               ⟨hxp.ne,hvx.symm,hsx.symm,hbx.symm,hxy,hx_w1⟩,
               ⟨hqv▸hpqne,hps,hpb_ne,
                (fun h=>hyP.2.2.2.2.2.2 ((h.symm▸(hqv▸hpq)).symm)),hpw1⟩,
               ⟨hvs,hvb,hvy,hvw1⟩,
               ⟨hsb,hsy,hsw1⟩,
               ⟨hby,hbw1⟩,hyw1⟩
        · by_cases hpv:p=v
          · exact c4_xv (hpv▸hxp)
          · by_cases hpw1:p=w1
            · exact c8_xw1 (hpw1▸hxp)
            · refine hno8 (e8 ha1w1 hy1w1.symm hyP.1.symm
               (mem_B.mp hb_Bpair).1.symm (mem_B.mp hbstar_B).1 (hqs▸hpq).symm
               hxp.symm hxP.1.symm ?_)
              simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
               List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
              exact ⟨⟨ha1nw1,ha1y,ha1b,ha1v,ha1s,
                (fun h=>no_edge_AB ha1 hbstar_B (h.symm▸(hqs▸hpq))),ha1x⟩,
               ⟨hyw1.symm,hbw1.symm,hvw1.symm,hsw1.symm,(fun h=>hpw1 h.symm),hx_w1.symm⟩,
               ⟨hby.symm,hvy.symm,hsy.symm,
                (fun h=>y_not_s hy ((h.symm▸(hqs▸hpq)).symm)),hyx⟩,
               ⟨hvb.symm,hsb.symm,hpb_ne.symm,hbx⟩,
               ⟨hvs,(fun h=>hpv h.symm),hvx⟩,
               ⟨(hqs▸hpqne).symm,hsx⟩,hxp.ne.symm⟩
        · refine hno8 (e8 (mem_A.mp ha1).1.symm huv
           (mem_B.mp hbstar_B).1 hbs hyP.1 (hqy▸hpq).symm hxp.symm hxP.1.symm ?_)
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
           List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
          exact ⟨⟨ha1u,ha1v,ha1s,ha1b,ha1y,
            (fun h=>y_not_A hy ha1 (h.symm▸(hqy▸hpq))),ha1x⟩,
           ⟨huv.ne,hus,hub,huy,
            (fun h=>hyP.2.2.2.2.2.1 (h.symm▸(hqy▸hpq))),hux⟩,
           ⟨hvs,hvb,hvy,(fun h=>hyP.2.2.2.2.2.2 (h.symm▸(hqy▸hpq))),hvx⟩,
           ⟨hsb,hsy,(fun h=>y_not_s hy (h.symm▸(hqy▸hpq))),hsx⟩,
           ⟨hby,hpb_ne.symm,hbx⟩,
           ⟨(hqy▸hpqne).symm,hyx⟩,hxp.ne.symm⟩
 have hdegApar:∀ x:V,G.Adj u x->x≠v ->
   (∃ y:V,G.Adj u y/\y≠v/\y≠x/\G.Adj x y)->4<=G.degree x:=by
  intro a0 ha0 hne0 hpartner
  by_contra hlt
  have hdeg3:G.degree a0=3:=by
   have h3:3<=G.degree a0:=hdegA a0 ha0 hne0
   omega
  obtain ⟨ap,hapu,hapv,hapa,haap⟩:=hpartner
  have ha0A:a0∈A:=mem_A.mpr ⟨ha0,hne0⟩
  have hapA:ap∈A:=mem_A.mpr ⟨hapu,hapv⟩
  have ha0u:G.Adj a0 u:=ha0.symm
  have hap_ne_u:ap≠u:=hapu.ne.symm
  have ha0_ne_u:a0≠u:=ha0u.ne
  have hpar_le:(nbh G a0 ∩ A).card<=1:=by
   refine Finset.card_le_one.mpr ?_
   intro c1 hc1 c2 hc2
   simp only [Finset.mem_inter,mNb] at hc1 hc2
   exact eq_of_common_neighbors hno4 ha0.ne (mem_A.mp hc1.2).1 hc1.1
    (mem_A.mp hc2.2).1 hc2.1
  have hap_inter:ap∈nbh G a0 ∩ A :=
   Finset.mem_inter.mpr ⟨(mNb G a0 ap).mpr haap,hapA⟩
  have hN3:(nbh G a0).card=3:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg3
  have hch_ge:1<=(ChA a0).card:=by
   have hsub:nbh G a0⊆ChA a0 ∪ insert u (nbh G a0 ∩ A):=by
    intro z hz
    by_cases hzA:z∈insert u A
    · refine Finset.mem_union_right _ ?_
      rcases Finset.mem_insert.mp hzA with rfl|hzA'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz,hzA'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hzA⟩)
   have hcap:(nbh G a0 ∩ A).card=1:=by
    have hpos:0<(nbh G a0 ∩ A).card:=Finset.card_pos.mpr ⟨ap,hap_inter⟩
    omega
   have hu_out:u∉nbh G a0 ∩ A:=fun h=>u_not_A (Finset.mem_inter.mp h).2
   have hins:(insert u (nbh G a0 ∩ A)).card=2:=by rw [Finset.card_insert_of_notMem hu_out,hcap]
   have hc1:=Finset.card_le_card hsub
   have hc2:=Finset.card_union_le (ChA a0) (insert u (nbh G a0 ∩ A))
   omega
  have hch_le:(ChA a0).card<=1:=by
   have hu_mem:u∈nbh G a0:=(mNb G a0 u).mpr ha0u
   have hap_mem:ap∈nbh G a0:=(mNb G a0 ap).mpr haap
   have hu_ch:u∉ChA a0:=fun h=>(chA_props ha0A h).2.1 rfl
   have hap_ch:ap∉ChA a0:=fun h=>(chA_props ha0A h).2.2.2.1 hapA
   have hux:u≠ap:=hap_ne_u.symm
   have hsub:insert u (insert ap (ChA a0))⊆nbh G a0:=by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · exact hu_mem
    · exact hap_mem
    · exact (Finset.mem_sdiff.mp hz).1
   have hu_ins:u∉insert ap (ChA a0):=by
    intro h
    rcases Finset.mem_insert.mp h with rfl|hch
    · exact hux rfl
    · exact hu_ch hch
   have hcard:(insert u (insert ap (ChA a0))).card=(ChA a0).card+2:=by rw [Finset.card_insert_of_notMem hu_ins,Finset.card_insert_of_notMem hap_ch]
   have:=Finset.card_le_card hsub
   omega
  have hch_one:(ChA a0).card=1:=by omega
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<(ChA a0).card)
  have hx_only:∀ x'∈ChA a0,x'=x:=by
   intro x' hx'
   by_contra hne
   have hcard:=Finset.card_erase_add_one hx
   rw [Finset.erase_eq,hch_one] at hcard
   have hx_out:x'∈ChA a0 \ {x} :=
    Finset.mem_sdiff.mpr ⟨hx',by simpa using hne⟩
   have hempty:ChA a0 \ {x}=∅:=Finset.card_eq_zero.mp (by omega)
   rw [hempty] at hx_out
   simp at hx_out
  have hxP:=chA_props ha0A hx
  have hxa:G.Adj x a0:=hxP.1.symm
  have hNsub:({u,ap,x}:Finset V)⊆nbh G a0:=by
   intro z hz
   simp only [Finset.mem_insert,Finset.mem_singleton] at hz
   rcases hz with hzu|hzap|hzx
   · rw [hzu]; exact (mNb G a0 u).mpr ha0u
   · rw [hzap]; exact (mNb G a0 ap).mpr haap
   · rw [hzx]; exact (mNb G a0 x).mpr hxP.1
  have hNcard3:({u,ap,x}:Finset V).card=3:=by
   have hu_out:u∉({ap,x}:Finset V):=by
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h
    · exact hap_ne_u.symm h
    · exact hxP.2.1.symm h
   have hap_out:ap∉({x}:Finset V):=by
    intro h
    exact hxP.2.2.2.1 (Finset.mem_singleton.mp h▸hapA)
   rw [Finset.card_insert_of_notMem hu_out,Finset.card_insert_of_notMem hap_out,
    Finset.card_singleton]
  have hNeq:({u,ap,x}:Finset V)=nbh G a0 :=
   Finset.eq_of_subset_of_card_le hNsub (by simp [hN3,hNcard3])
  have not_adj_a0:∀ {z},z≠u->z≠ap->z≠x->¬ G.Adj a0 z:=by
   intro z hzu hzap hzx hz
   have hzmem:z∈({u,ap,x}:Finset V):=by
    rw [hNeq]
    exact (mNb G a0 z).mpr hz
   simp only [Finset.mem_insert,Finset.mem_singleton] at hzmem
   rcases hzmem with rfl|rfl|rfl
   · exact hzu rfl
   · exact hzap rfl
   · exact hzx rfl
  have hpar_ap:(nbh G ap ∩ A).card<=1:=by
   refine Finset.card_le_one.mpr ?_
   intro c1 hc1 c2 hc2
   simp only [Finset.mem_inter,mNb] at hc1 hc2
   exact eq_of_common_neighbors hno4 hapu.ne (mem_A.mp hc1.2).1 hc1.1
    (mem_A.mp hc2.2).1 hc2.1
  have ha0_inter:a0∈nbh G ap ∩ A :=
   Finset.mem_inter.mpr ⟨(mNb G ap a0).mpr haap.symm,ha0A⟩
  have ht_pos:0<(nbh G ap \ {u,a0}).card:=by
   have h1:=le_card_sdiff_add_card (nbh G ap) ({u,a0}:Finset V)
   have hpair:({u,a0}:Finset V).card=2:=by rw [Finset.card_insert_of_notMem (by simp [ha0_ne_u.symm]),Finset.card_singleton]
   have h3:3<=(nbh G ap).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdegA ap hapu hapv
   omega
  obtain ⟨t,ht_sdiff⟩:=Finset.card_pos.mp ht_pos
  have htap:G.Adj ap t :=
   (mNb G ap t).mp (Finset.mem_sdiff.mp ht_sdiff).1
  have ht_ne_pair:t≠u/\t≠a0:=by simpa using (Finset.mem_sdiff.mp ht_sdiff).2
  have htA:t∉A:=by
   intro htA
   have ht_inter:t∈nbh G ap ∩ A :=
    Finset.mem_inter.mpr ⟨(mNb G ap t).mpr htap,htA⟩
   exact ht_ne_pair.2
    ((Finset.card_le_one.mp hpar_ap) t ht_inter a0 ha0_inter)
  have ht:t∈ChA ap:=by
   refine Finset.mem_sdiff.mpr ⟨(mNb G ap t).mpr htap,?_⟩
   intro hin
   rcases Finset.mem_insert.mp hin with rfl|htA'
   · exact ht_ne_pair.1 rfl
   · exact htA htA'
  have htP:=chA_props hapA ht
  have hxt:x≠t:=fun h =>
   hapa (chA_unique hapA ha0A (h▸ht) hxP.1)
  have hxt_adj:¬ G.Adj x t:=by
   intro hxta
   exact hno4 (e4 hxa haap htap hxta.symm
    (fun h=>hxP.2.2.2.1 (h▸hapA)) ht_ne_pair.2.symm)
  obtain ⟨b,hbmem⟩:=Finset.card_pos.mp hb_rem_pos
  have hbB:b∈B:=(Finset.mem_sdiff.mp hbmem).1
  have hb_out:b∉insert bstar (nbh G bstar ∩ B) :=
   (Finset.mem_sdiff.mp hbmem).2
  have hb_ne_s:b≠bstar:=fun h=>hb_out (h▸Finset.mem_insert_self _ _)
  have hbbs:¬ G.Adj bstar b:=by
   intro h
   exact hb_out (Finset.mem_insert_of_mem
    (Finset.mem_inter.mpr ⟨(mNb G bstar b).mpr h,hbB⟩))
  have hvb:G.Adj v b:=(mem_B.mp hbB).1
  have hvbs:G.Adj v bstar:=(mem_B.mp hbstar_B).1
  have hx_not_b:¬ G.Adj x b:=by
   intro hxb
   have hxB:x∈ChB b:=by
    refine Finset.mem_sdiff.mpr ⟨(mNb G b x).mpr hxb.symm,?_⟩
    intro hin
    rcases Finset.mem_insert.mp hin with rfl|hxB'
    · exact hxP.2.2.1 rfl
    · exact hxP.2.2.2.2.1 hxB'
   exact hb_ne_s (hbstar_all a0 ha0A b hbB x hx hxB)
  have ht_not_b:¬ G.Adj t b:=by
   intro htb
   have htB:t∈ChB b:=by
    refine Finset.mem_sdiff.mpr ⟨(mNb G b t).mpr htb.symm,?_⟩
    intro hin
    rcases Finset.mem_insert.mp hin with rfl|htB'
    · exact htP.2.2.1 rfl
    · exact htP.2.2.2.2.1 htB'
   exact hb_ne_s (hbstar_all ap hapA b hbB t ht htB)
  have hbt:b≠t:=fun h=>htP.2.2.2.2.1 (h▸hbB)
  have hbx:b≠x:=fun h=>hxP.2.2.2.2.1 (h▸hbB)
  have hba0:b≠a0:=fun h=>AB_disj ha0A (h▸hbB)
  have hbap:b≠ap:=fun h=>AB_disj hapA (h▸hbB)
  have hbu:b≠u:=(mem_B.mp hbB).2
  have hbv:b≠v:=hvb.ne.symm
  have hs_a0:bstar≠a0:=fun h=>AB_disj ha0A (h▸hbstar_B)
  have hs_ap:bstar≠ap:=fun h=>AB_disj hapA (h▸hbstar_B)
  have hs_u:bstar≠u:=(mem_B.mp hbstar_B).2
  have hs_v:bstar≠v:=hvbs.ne.symm
  have hs_x:bstar≠x:=fun h=>hxP.2.2.2.2.1 (h▸hbstar_B)
  have hs_t:bstar≠t:=fun h=>htP.2.2.2.2.1 (h▸hbstar_B)
  have hv_a0:v≠a0:=(mem_A.mp ha0A).2.symm
  have hv_ap:v≠ap:=hapv.symm
  have hv_x:v≠x:=hxP.2.2.1.symm
  have hv_t:v≠t:=htP.2.2.1.symm
  have ha0_ap:a0≠ap:=haap.ne
  have ha0_t:a0≠t:=ht_ne_pair.2.symm
  have ha0_x:a0≠x:=hxP.1.ne
  have hap_t:ap≠t:=htap.ne
  have hap_x:ap≠x:=fun h=>hxP.2.2.2.1 (h▸hapA)
  by_cases hxb:G.Adj x bstar
  · have htb_ne:t≠b:=hbt.symm
    rcases exists_short_path htb_ne (hdiam t b) with hdir|⟨r,htr,hrb⟩ |
     ⟨r,q,htr,hrq,hqb,hrt,hrb_ne,hqt,hqb_ne,hrqne⟩
    · exact ht_not_b hdir
    · have hr_v:r≠v:=fun h=>htP.2.2.2.2.2.2 (h▸htr.symm)
      have hr_s:r≠bstar:=fun h=>hbbs (h▸hrb)
      have hr_x:r≠x:=fun h=>hx_not_b (h▸hrb)
      have hr_a0:r≠a0:=fun h=>no_edge_AB ha0A hbB (h▸hrb)
      have hr_ap:r≠ap:=fun h=>no_edge_AB hapA hbB (h▸hrb)
      have hr_u:r≠u:=fun h=>htP.2.2.2.2.2.1 (h▸htr.symm)
      refine hno8 (e8 hrb hvb.symm hvbs hxb.symm hxa haap htap htr ?_)
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
       List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
      exact ⟨⟨hrb.ne,hr_v,hr_s,hr_x,hr_a0,hr_ap,htr.ne.symm⟩,
       ⟨hbv,hb_ne_s,hbx,hba0,hbap,hbt⟩,
       ⟨hvbs.ne,hv_x,hv_a0,hv_ap,hv_t⟩,
       ⟨hs_x,hs_a0,hs_ap,hs_t⟩,
       ⟨hxa.ne,hap_x.symm,hxt⟩,
       ⟨ha0_ap,ha0_t⟩,hap_t⟩
    · by_cases hr_ap:r=ap
      · have hq_v:q≠v:=fun h =>
         AB_disj hapA (mem_B.mpr ⟨(h▸(hr_ap▸hrq)).symm,hap_ne_u⟩)
        have hq_s:q≠bstar:=fun h =>
         no_edge_AB hapA hbstar_B (h▸(hr_ap▸hrq))
        have hq_x:q≠x:=fun h=>hx_not_b (h▸hqb)
        have hq_a0:q≠a0:=fun h=>no_edge_AB ha0A hbB (h▸hqb)
        have hq_u:q≠u:=fun h =>
         AB_disj (mem_A.mpr ⟨h▸hqb,hbv⟩) hbB
        have hq_ap:q≠ap:=fun h=>hrqne (hr_ap.trans h.symm)
        refine hno8 (e8 hqb hvb.symm hvbs hxb.symm hxa ha0u hapu
         (hr_ap▸hrq) ?_)
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
         List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
        exact ⟨⟨hqb.ne,hq_v,hq_s,hq_x,hq_a0,hq_u,hq_ap⟩,
         ⟨hbv,hb_ne_s,hbx,hba0,hbu,hbap⟩,
         ⟨hvbs.ne,hv_x,hv_a0,huv.ne.symm,hv_ap⟩,
         ⟨hs_x,hs_a0,hs_u,hs_ap⟩,
         ⟨hxa.ne,hxP.2.1,hap_x.symm⟩,
         ⟨ha0_ne_u,ha0_ap⟩,hapu.ne⟩
      · by_cases hr_s:r=bstar
        · by_cases hq_v:q=v
          · have htbs:G.Adj t bstar:=hr_s▸htr
            obtain ⟨w,hw⟩:=Finset.card_pos.mp (hChB_pos hbB)
            have hwP:=chB_props hbB hw
            have hw_x:w≠x:=fun h =>
             hb_ne_s (hbstar_all a0 ha0A b hbB x hx (h▸hw))
            have hw_t:w≠t:=fun h =>
             hb_ne_s (hbstar_all ap hapA b hbB t ht (h▸hw))
            have hw_not_bs:¬ G.Adj w bstar:=by
             intro hws
             exact hno4 (e4 hwP.1.symm hvb.symm hvbs hws.symm
              hwP.2.2.1 hb_ne_s)
            have w_not_A:∀ {z},z∈A->¬ G.Adj z w:=by
             intro z hz hzw
             have hwch:w∈ChA z:=by
              refine Finset.mem_sdiff.mpr ⟨(mNb G z w).mpr hzw,?_⟩
              intro hin
              rcases Finset.mem_insert.mp hin with rfl|hwA
              · exact hwP.2.1 rfl
              · exact hwP.2.2.2.1 hwA
             exact hb_ne_s (hbstar_all z hz b hbB w hwch hw)
            rcases exists_short_path hw_x (hdiam w x) with hdir|⟨m,hwm,hmx⟩ |
             ⟨m,n,hwm,hmn,hnx,hm_w,hm_x,hn_w,hn_x,hmn_ne⟩
            · refine hno8 (e8 hxP.1 hdir.symm hwP.1.symm hvb.symm
               hvbs htbs.symm htap.symm haap.symm ?_)
              simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
               List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
              exact ⟨⟨ha0_x,(fun h=>hwP.2.2.2.1 (h▸ha0A)),hba0.symm,(mem_A.mp ha0A).2,
                hs_a0.symm,ha0_t,ha0_ap⟩,
               ⟨hw_x.symm,hbx.symm,hxP.2.2.1,hs_x.symm,hxt,hap_x.symm⟩,
               ⟨hwP.1.ne.symm,hwP.2.2.1,(fun h=>hwP.2.2.2.2.1 (h▸hbstar_B)),hw_t,
                (fun h=>hwP.2.2.2.1 (h▸hapA))⟩,
               ⟨hbv,hb_ne_s,hbt,hbap⟩,
               ⟨hvbs.ne,hv_t,hv_ap⟩,
               ⟨hs_t,hs_ap⟩,hap_t.symm⟩
            · have hm_b:m≠b:=fun h=>hx_not_b (h▸hmx).symm
              have hm_v:m≠v:=fun h=>hxP.2.2.2.2.2.2 (h▸hmx)
              have hm_u:m≠u:=fun h=>hxP.2.2.2.2.2.1 (h▸hmx)
              have hm_ap:m≠ap:=fun h =>
               hapa (chA_unique ha0A hapA hx (h▸hmx)).symm
              have hm_a0:m≠a0:=fun h=>w_not_A ha0A (h▸hwm.symm)
              have hm_t:m≠t:=fun h=>hxt_adj (h▸hmx).symm
              refine hno8 (e8 hwm.symm hwP.1.symm hvb.symm huv.symm
               hapu haap.symm hxP.1 hmx.symm ?_)
              simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
               List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
              exact ⟨⟨hwm.ne.symm,hm_b,hm_v,hm_u,hm_ap,hm_a0,hmx.ne⟩,
               ⟨hwP.1.ne.symm,hwP.2.2.1,hwP.2.1,(fun h=>hwP.2.2.2.1 (h▸hapA)),
                (fun h=>hwP.2.2.2.1 (h▸ha0A)),hw_x⟩,
               ⟨hbv,hbu,hbap,hba0,hbx⟩,
               ⟨huv.ne.symm,hv_ap,hv_a0,hv_x⟩,
               ⟨hapu.ne,ha0_ne_u.symm,hxP.2.1.symm⟩,
               ⟨ha0_ap.symm,hap_x⟩,ha0_x⟩
            · by_cases hm_b:m=b
              · have hn_bs:n≠bstar:=fun h=>hbbs ((h▸(hm_b▸hmn)).symm)
                have hn_t:n≠t:=fun h=>hxt_adj (h▸hnx).symm
                have hn_ap:n≠ap:=fun h =>
                 hapa (chA_unique ha0A hapA hx (h▸hnx)).symm
                have hn_u:n≠u:=fun h=>hxP.2.2.2.2.2.1 (h▸hnx)
                have hn_v:n≠v:=fun h=>hxP.2.2.2.2.2.2 (h▸hnx)
                have hn_b:n≠b:=fun h=>hmn_ne (hm_b.trans h.symm)
                refine hno8 (e8 hnx hxb htbs.symm htap.symm
                 hapu.symm huv hvb (hm_b▸hmn) ?_)
                simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
                 List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                exact ⟨⟨hnx.ne,hn_bs,hn_t,hn_ap,hn_u,hn_v,hn_b⟩,
                 ⟨hs_x.symm,hxt,hap_x.symm,hxP.2.1,hxP.2.2.1,hbx.symm⟩,
                 ⟨hs_t,hs_ap,hs_u,hs_v,hb_ne_s.symm⟩,
                 ⟨hap_t.symm,ht_ne_pair.1,htP.2.2.1,htb_ne⟩,
                 ⟨hap_ne_u,hapv,hbap.symm⟩,
                 ⟨huv.ne,hbu.symm⟩,hbv.symm⟩
              · have hm_v:m≠v:=fun h=>hwP.2.2.2.2.2.2 (h▸hwm.symm)
                have hm_u:m≠u:=fun h=>hwP.2.2.2.2.2.1 (h▸hwm.symm)
                have hm_a0:m≠a0:=fun h=>w_not_A ha0A (h▸hwm.symm)
                have hm_ap:m≠ap:=fun h=>w_not_A hapA (h▸hwm.symm)
                have hn_b:n≠b:=fun h=>hx_not_b (h▸hnx).symm
                have hn_v:n≠v:=fun h=>hxP.2.2.2.2.2.2 (h▸hnx)
                have hn_u:n≠u:=fun h=>hxP.2.2.2.2.2.1 (h▸hnx)
                have hn_a0:n≠a0:=fun h =>
                 not_adj_a0 hm_u hm_ap hm_x (h▸hmn).symm
                have hn_t:n≠t:=fun h=>hxt_adj (h▸hnx).symm
                refine hno8 (e8 hwm.symm hwP.1.symm hvb.symm huv.symm
                 ha0 hxP.1 hnx.symm hmn.symm ?_)
                simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
                 List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                exact ⟨⟨hm_w,hm_b,hm_v,hm_u,hm_a0,hm_x,hmn_ne⟩,
                 ⟨hwP.1.ne.symm,hwP.2.2.1,hwP.2.1,(fun h=>hwP.2.2.2.1 (h▸ha0A)),
                  hw_x,hn_w.symm⟩,
                 ⟨hbv,hbu,hba0,hbx,hn_b.symm⟩,
                 ⟨huv.ne.symm,hv_a0,hv_x,hn_v.symm⟩,
                 ⟨ha0.ne,hxP.2.1.symm,hn_u.symm⟩,
                 ⟨ha0_x,hn_a0.symm⟩,hn_x.symm⟩
          · exact hno4 (e4 (hr_s▸hrq).symm hvbs.symm hvb hqb.symm
             hq_v hb_ne_s.symm)
        · have hq_v:q≠v:=by
           intro hqv
           have hrv:G.Adj r v:=hqv▸hrq
           by_cases hru:r=u
           · exact htP.2.2.2.2.2.1 (hru▸htr).symm
           · have hrB:r∈B:=mem_B.mpr ⟨hrv.symm,hru⟩
             have htBr:t∈ChB r:=by
              refine Finset.mem_sdiff.mpr ⟨(mNb G r t).mpr htr.symm,?_⟩
              intro hin
              rcases Finset.mem_insert.mp hin with rfl|htB
              · exact htP.2.2.1 rfl
              · exact htP.2.2.2.2.1 htB
             exact hr_s (hbstar_all ap hapA r hrB t ht htBr)
          have hr_a0:r≠a0:=fun h =>
           not_adj_a0 ht_ne_pair.1 hap_t.symm hxt.symm (h▸htr).symm
          have hr_u:r≠u:=fun h=>htP.2.2.2.2.2.1 (h▸htr.symm)
          have hr_v:r≠v:=fun h=>htP.2.2.2.2.2.2 (h▸htr.symm)
          have hr_x:r≠x:=fun h=>hxt_adj (h▸htr).symm
          have hq_ap:q≠ap:=fun h=>no_edge_AB hapA hbB (h▸hqb)
          have hq_a0:q≠a0:=fun h=>no_edge_AB ha0A hbB (h▸hqb)
          have hq_u:q≠u:=fun h =>
           AB_disj (mem_A.mpr ⟨h▸hqb,hbv⟩) hbB
          have hq_x:q≠x:=fun h=>hx_not_b (h▸hqb)
          have hq_s:q≠bstar:=fun h=>hbbs (h▸hqb)
          refine hno8 (e8 hrq.symm htr.symm htap.symm haap.symm
           ha0u huv hvb hqb.symm ?_)
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
           List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
          exact ⟨⟨hrqne.symm,hqt,hq_ap,hq_a0,hq_u,hq_v,hqb_ne⟩,
           ⟨hrt,hr_ap,hr_a0,hr_u,hr_v,hrb_ne⟩,
           ⟨hap_t.symm,ht_ne_pair.2,ht_ne_pair.1,htP.2.2.1,htb_ne⟩,
           ⟨ha0_ap.symm,hap_ne_u,hapv,hbap.symm⟩,
           ⟨ha0_ne_u,(mem_A.mp ha0A).2,hba0.symm⟩,
           ⟨huv.ne,hbu.symm⟩,hvb.ne⟩
  · have hxb_ne:x≠b:=hbx.symm
    rcases exists_short_path hxb_ne (hdiam x b) with hdir|⟨w,hxw,hwb⟩ |
     ⟨p,q,hxp,hpq,hqb,hp_x,hp_b,hq_x,hq_b,hpq_ne⟩
    · exact hx_not_b hdir
    · have hw_ch:w∈ChB b:=by
       refine Finset.mem_sdiff.mpr ⟨(mNb G b w).mpr hwb.symm,?_⟩
       intro hin
       rcases Finset.mem_insert.mp hin with rfl|hwB
       · exact hxP.2.2.2.2.2.2 hxw.symm
       · have hxch:x∈ChB w:=by
          refine Finset.mem_sdiff.mpr ⟨(mNb G w x).mpr hxw.symm,?_⟩
          intro hin'
          rcases Finset.mem_insert.mp hin' with rfl|hxB
          · exact hxP.2.2.1 rfl
          · exact hxP.2.2.2.2.1 hxB
         exact hxb ((hbstar_all a0 ha0A w hwB x hx hxch)▸hxw)
      have hwP:=chB_props hbB hw_ch
      have hw_not_bs:¬ G.Adj w bstar:=by
       intro hws
       exact hno4 (e4 hwb hvb.symm hvbs hws.symm hwP.2.2.1 hb_ne_s)
      have hw_t:w≠t:=fun h =>
       hb_ne_s (hbstar_all ap hapA b hbB t ht (h▸hw_ch))
      have w_not_A:∀ {z},z∈A->¬ G.Adj z w:=by
       intro z hz hzw
       have hwch:w∈ChA z:=by
        refine Finset.mem_sdiff.mpr ⟨(mNb G z w).mpr hzw,?_⟩
        intro hin
        rcases Finset.mem_insert.mp hin with rfl|hwA
        · exact hwP.2.1 rfl
        · exact hwP.2.2.2.1 hwA
       exact hb_ne_s (hbstar_all z hz b hbB w hwch hw_ch)
      have hxs_ne:x≠bstar:=hs_x.symm
      rcases exists_short_path hxs_ne (hdiam x bstar) with hdir|⟨p,hxp,hpb⟩ |
       ⟨p,q,hxp,hpq,hqb,hp_x,hp_s,hq_x,hq_s,hpq_ne⟩
      · exact hxb hdir
      · by_cases hp_w:p=w
        · exact hw_not_bs (hp_w▸hpb)
        · have hp_x:p≠x:=hxp.ne.symm
          have hp_bs:p≠bstar:=hpb.ne
          have hp_b:p≠b:=fun h=>hbbs (h▸hpb).symm
          have hp_v:p≠v:=fun h=>hxP.2.2.2.2.2.2 (h▸hxp).symm
          have hp_u:p≠u:=fun h=>hxP.2.2.2.2.2.1 (h▸hxp).symm
          have hp_a0:p≠a0:=fun h=>no_edge_AB ha0A hbstar_B (h▸hpb)
          have hp_ap:p≠ap:=fun h=>no_edge_AB hapA hbstar_B (h▸hpb)
          have htp:t≠p:=fun h=>hxt_adj (h▸hxp)
          rcases exists_short_path htp (hdiam t p) with hdir|⟨s,hts,hsp⟩ |
           ⟨r,q,htr,hrq,hqp,hr_t,hr_p,hq_t,hq_p,hrq_ne⟩
          · refine hno8 (e8 hapu.symm huv hvb hwP.1 hxw.symm hxp
             hdir.symm htap.symm ?_)
            simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
             List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
            exact ⟨⟨hap_ne_u,hapv,hbap.symm,(fun h=>hwP.2.2.2.1 (h▸hapA)),hap_x,
              hp_ap.symm,hap_t⟩,
             ⟨huv.ne,hbu.symm,hwP.2.1.symm,hxP.2.1.symm,hp_u.symm,ht_ne_pair.1.symm⟩,
             ⟨hbv.symm,hwP.2.2.1.symm,hxP.2.2.1.symm,hp_v.symm,htP.2.2.1.symm⟩,
             ⟨hwP.1.ne,hbx,hp_b.symm,hbt⟩,
             ⟨hxw.ne.symm,(fun h=>hp_w h.symm),hw_t⟩,
             ⟨hxp.ne,hxt⟩,htp.symm⟩
          · by_cases h_sap:s=ap
            · exact hno4 (e4 haap (h_sap▸hsp) hxp.symm hxa
               hp_a0.symm hap_x)
            · by_cases h_sbs:s=bstar
              · refine hno8 (e8 hxw hwb hvb.symm hvbs
                 (h_sbs▸hts).symm htap.symm haap.symm hxP.1 ?_)
                simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
                 List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                exact ⟨⟨hxw.ne,hbx.symm,hxP.2.2.1,hs_x.symm,hxt,hap_x.symm,ha0_x.symm⟩,
                 ⟨hwb.ne,hwP.2.2.1,(fun h=>hwP.2.2.2.2.1 (h▸hbstar_B)),hw_t,
                  (fun h=>hwP.2.2.2.1 (h▸hapA)),(fun h=>hwP.2.2.2.1 (h▸ha0A))⟩,
                 ⟨hbv,hb_ne_s,hbt,hbap,hba0⟩,
                 ⟨hvbs.ne,hv_t,hv_ap,hv_a0⟩,
                 ⟨hs_t,hs_ap,hs_a0⟩,
                 ⟨hap_t.symm,ha0_t.symm⟩,ha0_ap.symm⟩
              · have hsv:s≠v:=fun h=>htP.2.2.2.2.2.2 (h▸hts).symm
                have hsu:s≠u:=fun h=>htP.2.2.2.2.2.1 (h▸hts).symm
                have hsa0:s≠a0:=fun h =>
                 not_adj_a0 ht_ne_pair.1 hap_t.symm hxt.symm (h▸hts).symm
                refine hno8 (e8 hsp hpb hvbs.symm huv.symm ha0 haap
                 htap hts ?_)
                simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
                 List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                exact ⟨⟨hsp.ne,h_sbs,hsv,hsu,hsa0,h_sap,hts.ne.symm⟩,
                 ⟨hpb.ne,hp_v,hp_u,hp_a0,hp_ap,htp.symm⟩,
                 ⟨hvbs.ne.symm,hs_u,hs_a0,hs_ap,hs_t⟩,
                 ⟨huv.ne.symm,hv_a0,hv_ap,hv_t⟩,
                 ⟨ha0.ne,hapu.ne,ht_ne_pair.1.symm⟩,
                 ⟨ha0_ap,ha0_t⟩,hap_t⟩
          · have hr_u:r≠u:=fun h=>htP.2.2.2.2.2.1 (h▸htr).symm
            have hr_v:r≠v:=fun h=>htP.2.2.2.2.2.2 (h▸htr).symm
            have hr_a0:r≠a0:=fun h =>
             not_adj_a0 ht_ne_pair.1 hap_t.symm hxt.symm (h▸htr).symm
            have hr_x:r≠x:=fun h=>hxt_adj (h▸htr).symm
            have hr_b:r≠b:=fun h=>ht_not_b (h▸htr)
            have hq_a0:q≠a0:=fun h=>not_adj_a0 hp_u hp_ap hp_x (h▸hqp)
            have hq_v:q≠v:=by
             intro hqv
             have hpv:G.Adj v p:=hqv▸hqp
             by_cases hpu:p=u
             · exact hxP.2.2.2.2.2.1 (hpu▸hxp).symm
             · have hpB:p∈B:=mem_B.mpr ⟨hpv,hpu⟩
               have hxch:x∈ChB p:=by
                refine Finset.mem_sdiff.mpr ⟨(mNb G p x).mpr hxp.symm,?_⟩
                intro hin
                rcases Finset.mem_insert.mp hin with rfl|hxB
                · exact hxP.2.2.1 rfl
                · exact hxP.2.2.2.2.1 hxB
               exact hp_bs (hbstar_all a0 ha0A p hpB x hx hxch)
            by_cases hq_b:q=b
            · exact hno4 (e4 hvb.symm hvbs hpb.symm (hq_b▸hqp).symm
               hb_ne_s hp_v.symm)
            · by_cases hq_ap:q=ap
              · exact hno4 (e4 hxP.1 hxp (hq_ap▸hqp).symm haap.symm
                 hp_a0.symm hap_x.symm)
              · by_cases hr_ap:r=ap
                · by_cases hq_u:q=u
                  · exact hno4 (e4 hxP.1 hxp (hq_u▸hqp).symm ha0
                     hp_a0.symm hxP.2.1)
                  · have hq_w:q≠w:=fun h=>w_not_A hapA (h▸(hr_ap▸hrq))
                    have hq_x:q≠x:=fun h =>
                     hapa (chA_unique ha0A hapA hx (h▸(hr_ap▸hrq))).symm
                    have hq_s:q≠bstar:=fun h =>
                     no_edge_AB hapA hbstar_B (h▸(hr_ap▸hrq))
                    have hq_apr:q≠ap:=fun h=>hrq_ne (hr_ap.trans h.symm)
                    refine hno8 (e8 (hr_ap▸hrq).symm hapu.symm huv
                     hvb hwP.1 hxw.symm hxp hqp.symm ?_)
                    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
                     not_or,List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                    exact ⟨⟨hq_apr,hq_u,hq_v,hq_b,hq_w,hq_x,hq_p⟩,
                     ⟨hap_ne_u,hapv,hbap.symm,(fun h=>hwP.2.2.2.1 (h▸hapA)),hap_x,
                      hp_ap.symm⟩,
                     ⟨huv.ne,hbu.symm,hwP.2.1.symm,hxP.2.1.symm,hp_u.symm⟩,
                     ⟨hbv.symm,hwP.2.2.1.symm,hxP.2.2.1.symm,hp_v.symm⟩,
                     ⟨hwP.1.ne,hbx,hp_b.symm⟩,
                     ⟨hxw.ne.symm,(fun h=>hp_w h.symm)⟩,hxp.ne⟩
                · by_cases hr_w:r=w
                  · by_cases hq_x:q=x
                    · refine hno8 (e8 htap (hr_w▸htr)
                       (hq_x▸(hr_w▸hrq)) hxp hpb hvbs.symm huv.symm hapu ?_)
                      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
                       not_or,List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                      exact ⟨⟨hap_t,(fun h=>hwP.2.2.2.1 (h▸hapA)),hap_x,hp_ap.symm,
                        hs_ap.symm,hapv,hap_ne_u⟩,
                       ⟨hw_t.symm,hxt.symm,htp,hs_t.symm,hv_t.symm,ht_ne_pair.1⟩,
                       ⟨hxw.ne.symm,(fun h=>hp_w h.symm),
                        (fun h=>hwP.2.2.2.2.1 (h▸hbstar_B)),
                        hwP.2.2.1,hwP.2.1⟩,
                       ⟨hxp.ne,hs_x.symm,hxP.2.2.1,hxP.2.1⟩,
                       ⟨hp_bs,hp_v,hp_u⟩,
                       ⟨hvbs.ne.symm,hs_u⟩,huv.ne.symm⟩
                    · exact hno4 (e4 hqp hxp.symm hxw (hr_w▸hrq)
                       hq_x hp_w)
                  · by_cases hq_u:q=u
                    · exact hno4 (e4 htr.symm htap.symm hapu.symm
                       (hq_u▸hrq).symm hr_ap ht_ne_pair.1)
                    · by_cases hq_x:q=x
                      · refine hno8 (e8 (hq_x▸hrq) hxw hwb hvb.symm
                         huv.symm hapu htap htr ?_)
                        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
                         not_or,List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                        exact ⟨⟨hr_x,hr_w,hr_b,hr_v,hr_u,hr_ap,hr_t⟩,
                         ⟨hxw.ne,hbx.symm,hxP.2.2.1,hxP.2.1,hap_x.symm,hxt⟩,
                         ⟨hwb.ne,hwP.2.2.1,hwP.2.1,(fun h=>hwP.2.2.2.1 (h▸hapA)),
                          hw_t⟩,
                         ⟨hbv,hbu,hbap,hbt⟩,
                         ⟨huv.ne.symm,hv_ap,hv_t⟩,
                         ⟨hap_ne_u.symm,ht_ne_pair.1.symm⟩,hap_t⟩
                      · refine hno8 (e8 hrq.symm htr.symm htap.symm
                         hapu.symm ha0 hxP.1 hxp hqp.symm ?_)
                        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
                         not_or,List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
                        exact ⟨⟨hrq_ne.symm,hq_t,hq_ap,hq_u,hq_a0,hq_x,hq_p⟩,
                         ⟨hr_t,hr_ap,hr_u,hr_a0,hr_x,hr_p⟩,
                         ⟨hap_t.symm,ht_ne_pair.1,ha0_t.symm,hxt.symm,htp⟩,
                         ⟨hap_ne_u,ha0_ap.symm,hap_x,hp_ap.symm⟩,
                         ⟨ha0.ne,hxP.2.1.symm,hp_u.symm⟩,
                         ⟨ha0_x,hp_a0.symm⟩,hxp.ne⟩
      · have hp_a0:p≠a0:=by
         intro hp
         have haq:G.Adj a0 q:=hp▸hpq
         have hqu:q≠u:=fun h =>
          AB_disj (mem_A.mpr ⟨h▸hqb,hs_v⟩) hbstar_B
         have hqap:q≠ap:=fun h=>no_edge_AB hapA hbstar_B (h▸hqb)
         exact not_adj_a0 hqu hqap hq_x haq
        have hp_ap:p≠ap:=fun h =>
         hapa (chA_unique ha0A hapA hx (h▸hxp).symm).symm
        have hp_u:p≠u:=fun h=>hxP.2.2.2.2.2.1 (h▸hxp).symm
        have hp_v:p≠v:=fun h=>hxP.2.2.2.2.2.2 (h▸hxp).symm
        have hq_a0:q≠a0:=fun h=>no_edge_AB ha0A hbstar_B (h▸hqb)
        have hq_ap:q≠ap:=fun h=>no_edge_AB hapA hbstar_B (h▸hqb)
        have hq_u:q≠u:=fun h =>
         AB_disj (mem_A.mpr ⟨h▸hqb,hs_v⟩) hbstar_B
        have hq_v:q≠v:=by
         intro hqv
         have hpv:G.Adj p v:=hqv▸hpq
         by_cases hpu:p=u
         · exact hxP.2.2.2.2.2.1 (hpu▸hxp).symm
         · have hpB:p∈B:=mem_B.mpr ⟨hpv.symm,hpu⟩
           have hxch:x∈ChB p:=by
            refine Finset.mem_sdiff.mpr ⟨(mNb G p x).mpr hxp.symm,?_⟩
            intro hin
            rcases Finset.mem_insert.mp hin with rfl|hxB
            · exact hxP.2.2.1 rfl
            · exact hxP.2.2.2.2.1 hxB
           exact hp_s (hbstar_all a0 ha0A p hpB x hx hxch)
        refine hno8 (e8 hxp.symm hxa haap hapu.symm huv hvbs hqb.symm
         hpq.symm ?_)
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
         List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
        exact ⟨⟨hp_x,hp_a0,hp_ap,hp_u,hp_v,hp_s,hpq_ne⟩,
         ⟨hxa.ne,hap_x.symm,hxP.2.1,hxP.2.2.1,hs_x.symm,hq_x.symm⟩,
         ⟨ha0_ap,ha0_ne_u,(mem_A.mp ha0A).2,hs_a0.symm,hq_a0.symm⟩,
         ⟨hap_ne_u,hapv,hs_ap.symm,hq_ap.symm⟩,
         ⟨huv.ne,hs_u.symm,hq_u.symm⟩,
         ⟨hvbs.ne,hq_v.symm⟩,hq_s.symm⟩
    · have hp_a0:p≠a0:=by
       intro hp
       have haq:G.Adj a0 q:=hp▸hpq
       have hqu:q≠u:=fun h=>AB_disj (mem_A.mpr ⟨h▸hqb,hbv⟩) hbB
       have hqap:q≠ap:=fun h=>no_edge_AB hapA hbB (h▸hqb)
       exact not_adj_a0 hqu hqap hq_x haq
      have hp_ap:p≠ap:=fun h =>
       hapa (chA_unique ha0A hapA hx (h▸hxp).symm).symm
      have hp_u:p≠u:=fun h=>hxP.2.2.2.2.2.1 (h▸hxp).symm
      have hp_v:p≠v:=fun h=>hxP.2.2.2.2.2.2 (h▸hxp).symm
      have hp_t:p≠t:=fun h=>hxt_adj (h▸hxp)
      have hq_a0:q≠a0:=fun h=>no_edge_AB ha0A hbB (h▸hqb)
      have hq_ap:q≠ap:=fun h=>no_edge_AB hapA hbB (h▸hqb)
      have hq_u:q≠u:=fun h=>AB_disj (mem_A.mpr ⟨h▸hqb,hbv⟩) hbB
      have hq_t:q≠t:=fun h=>ht_not_b (h▸hqb)
      have hq_v:q≠v:=by
       intro hqv
       have hpv:G.Adj p v:=hqv▸hpq
       by_cases hpu:p=u
       · exact hxP.2.2.2.2.2.1 (hpu▸hxp).symm
       · have hpB:p∈B:=mem_B.mpr ⟨hpv.symm,hpu⟩
         have hxch:x∈ChB p:=by
          refine Finset.mem_sdiff.mpr ⟨(mNb G p x).mpr hxp.symm,?_⟩
          intro hin
          rcases Finset.mem_insert.mp hin with rfl|hxB
          · exact hxP.2.2.1 rfl
          · exact hxP.2.2.2.2.1 hxB
         exact hxb ((hbstar_all a0 ha0A p hpB x hx hxch)▸hxp)
      refine hno8 (e8 hxp.symm hxa haap hapu.symm huv hvb hqb.symm
       hpq.symm ?_)
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
       List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
      exact ⟨⟨hp_x,hp_a0,hp_ap,hp_u,hp_v,hp_b,hpq_ne⟩,
       ⟨hxa.ne,hap_x.symm,hxP.2.1,hxP.2.2.1,hbx.symm,hq_x.symm⟩,
       ⟨ha0_ap,ha0_ne_u,(mem_A.mp ha0A).2,hba0.symm,hq_a0.symm⟩,
       ⟨hap_ne_u,hapv,hbap.symm,hq_ap.symm⟩,
       ⟨huv.ne,hbu.symm,hq_u.symm⟩,
       ⟨hbv.symm,hq_v.symm⟩,hq_b.symm⟩
 have hChA_card:∀ {a},a∈A->2<=(ChA a).card:=by
  intro a ha
  have hau:G.Adj u a:=(mem_A.mp ha).1
  have hpar_le:(nbh G a ∩ A).card<=1:=by
   refine Finset.card_le_one.mpr ?_
   intro a1 ha1 a2 ha2
   simp only [Finset.mem_inter,mNb] at ha1 ha2
   exact eq_of_common_neighbors hno4 hau.ne (mem_A.mp ha1.2).1 ha1.1
    (mem_A.mp ha2.2).1 ha2.1
  have hsub:nbh G a⊆ChA a ∪ (insert u (nbh G a ∩ A)):=by
   intro z hz
   by_cases hzA:z∈insert u A
   · refine Finset.mem_union_right _ ?_
     rcases Finset.mem_insert.mp hzA with rfl|hzA'
     · exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz,hzA'⟩)
   · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hzA⟩)
  have hgap:(nbh G a ∩ A).card+3<=(nbh G a).card:=by
   by_cases hpar:(nbh G a ∩ A).Nonempty
   · obtain ⟨y,hy⟩:=hpar
     have hyA:y∈A:=(Finset.mem_inter.mp hy).2
     have hyadj:G.Adj a y:=(mNb G a y).mp (Finset.mem_inter.mp hy).1
     have h4:4<=(nbh G a).card:=by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using
       hdegApar a hau (mem_A.mp ha).2
        ⟨y,(mem_A.mp hyA).1,(mem_A.mp hyA).2,hyadj.ne.symm,hyadj⟩
     omega
   · have h3:3<=(nbh G a).card:=by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using
       hdegA a hau (mem_A.mp ha).2
     have hempty:nbh G a ∩ A=∅:=Finset.not_nonempty_iff_eq_empty.mp hpar
     have h0:(nbh G a ∩ A).card=0:=by simp [hempty]
     omega
  have hc1:=Finset.card_le_card hsub
  have hc2:=Finset.card_union_le (ChA a) (insert u (nbh G a ∩ A))
  have hc3:=Finset.card_insert_le u (nbh G a ∩ A)
  omega
 obtain ⟨b,hb_sdiff⟩:=Finset.card_pos.mp hb_rem_pos
 have hb_B:b∈B:=(Finset.mem_sdiff.mp hb_sdiff).1
 have hb_not_bstar:b≠bstar:=fun h =>
  (Finset.mem_sdiff.mp hb_sdiff).2 (by simp [h])
 have hb_not_adj_bstar:¬ G.Adj bstar b:=fun h =>
  (Finset.mem_sdiff.mp hb_sdiff).2
   (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(mNb G bstar b).mpr h,hb_B⟩))
 have chB_b_not_adj_A:∀ {y a},y∈ChB b->a∈A->¬ G.Adj a y:=by
  intro y a hy ha hay
  have hp:=chB_props hb_B hy
  have hy_chA:y∈ChA a:=Finset.mem_sdiff.mpr
   ⟨(mNb G a y).mpr hay,by simp [hp.2.1,hp.2.2.2.1]⟩
  exact hb_not_bstar (hbstar_all a ha b hb_B y hy_chA hy)
 have chA_not_adj_b:∀ {a x},a∈A->x∈ChA a->¬ G.Adj b x:=by
  intro a x ha hx hbx
  have hp:=chA_props ha hx
  have hx_chB:x∈ChB b:=Finset.mem_sdiff.mpr
   ⟨(mNb G b x).mpr hbx,by simp [hp.2.2.1,hp.2.2.2.2.1]⟩
  exact hb_not_bstar (hbstar_all a ha b hb_B x hx hx_chB)
 have chA_chB_b_disj:∀ {a x},a∈A->x∈ChA a->x∉ChB b:=fun ha hx hxB =>
  chA_not_adj_b ha hx (chB_props hb_B hxB).1
 have chA_not_adj_bhat:∀ {a x bhat},a∈A->x∈ChA a->bhat∈B->G.Adj b bhat ->
   ¬ G.Adj bhat x:=by
  intro a x bhat ha hx hbhat hbbhat hbhatx
  have hp:=chA_props ha hx
  have hx_chB:x∈ChB bhat:=Finset.mem_sdiff.mpr
   ⟨(mNb G bhat x).mpr hbhatx,by simp [hp.2.2.1,hp.2.2.2.2.1]⟩
  have hbhat_eq:bhat=bstar:=hbstar_all a ha bhat hbhat x hx hx_chB
  exact hb_not_adj_bstar (hbhat_eq▸hbbhat.symm)
 let Reaches:V->V->Prop:=fun y a=>y∈ChB b/\a∈A/\∃ x∈ChA a,G.Adj y x
 let Linked:V->Prop:=fun y=>∃ a,Reaches y a
 have funnel_contradiction:∀ {y1 y2 a1 a2},y1≠y2->a1≠a2 ->
   Reaches y1 a1->Reaches y2 a2->False:=by
  intro y1 y2 a1 a2 hy12 ha12 ⟨hy1,ha1,x1,hx1,hy1x1⟩ ⟨hy2,ha2,x2,hx2,hy2x2⟩
  have hp_y1:=chB_props hb_B hy1
  have hp_y2:=chB_props hb_B hy2
  have hp_x1:=chA_props ha1 hx1
  have hp_x2:=chA_props ha2 hx2
  have hx12:x1≠x2:=fun h=>ha12 (chA_unique ha1 ha2 hx1 (h▸hp_x2.1))
  have hx1y1:x1≠y1:=fun h=>chA_chB_b_disj ha1 hx1 (h▸hy1)
  have hx1y2:x1≠y2:=fun h=>chA_chB_b_disj ha1 hx1 (h▸hy2)
  have hx2y1:x2≠y1:=fun h=>chA_chB_b_disj ha2 hx2 (h▸hy1)
  have hx2y2:x2≠y2:=fun h=>chA_chB_b_disj ha2 hx2 (h▸hy2)
  have hba1:b≠a1:=fun h=>AB_disj ha1 (h▸hb_B)
  have hba2:b≠a2:=fun h=>AB_disj ha2 (h▸hb_B)
  have hbu:b≠u:=(mem_B.mp hb_B).2
  have ha1u:a1≠u:=(mem_A.mp ha1).1.ne.symm
  have ha2u:a2≠u:=(mem_A.mp ha2).1.ne.symm
  have hby1_ne:b≠y1:=hp_y1.1.ne
  have hby2_ne:b≠y2:=hp_y2.1.ne
  have hbx1_ne:b≠x1:=fun h=>hp_x1.2.2.2.2.1 (h▸hb_B)
  have hbx2_ne:b≠x2:=fun h=>hp_x2.2.2.2.2.1 (h▸hb_B)
  have hy1a1_ne:y1≠a1:=fun h=>hp_y1.2.2.2.1 (h▸ha1)
  have hy1a2_ne:y1≠a2:=fun h=>hp_y1.2.2.2.1 (h▸ha2)
  have hy2a1_ne:y2≠a1:=fun h=>hp_y2.2.2.2.1 (h▸ha1)
  have hy2a2_ne:y2≠a2:=fun h=>hp_y2.2.2.2.1 (h▸ha2)
  have hx1a1_ne:x1≠a1:=hp_x1.1.ne.symm
  have hx1a2_ne:x1≠a2:=fun h=>hp_x1.2.2.2.1 (h▸ha2)
  have hx2a1_ne:x2≠a1:=fun h=>hp_x2.2.2.2.1 (h▸ha1)
  have hx2a2_ne:x2≠a2:=hp_x2.1.ne.symm
  refine hno8 (e8 hp_y1.1 hy1x1 hp_x1.1.symm
   (mem_A.mp ha1).1.symm (mem_A.mp ha2).1 hp_x2.1 hy2x2.symm hp_y2.1.symm ?_)
  simp [hby1_ne,hbx1_ne,hba1,hbu,hba2,hbx2_ne,hby2_ne,
   hx1y1.symm,hy1a1_ne,hp_y1.2.1,hy1a2_ne,hx2y1.symm,hy12,
   hx1a1_ne,hp_x1.2.1,hx1a2_ne,hx12,hx1y2,
   ha1u,ha12,hx2a1_ne.symm,hy2a1_ne.symm,
   ha2u.symm,hp_x2.2.1.symm,hp_y2.2.1.symm,
   hx2a2_ne.symm,hy2a2_ne.symm,hx2y2]
 have funnel_dichotomy :
   (∃ y0∈ChB b,Linked y0/\∀ y∈ChB b,Linked y->y=y0) \/
   (∃ a∈A,∀ y∈ChB b,∀ x∈ChA a,¬ G.Adj y x):=by
  by_cases huniq:∃ y0∈ChB b,Linked y0/\∀ y∈ChB b,Linked y->y=y0
  · exact Or.inl huniq
  · right
    by_cases hex:∃ y1∈ChB b,Linked y1
    · obtain ⟨y1,hy1,a0,hreach1⟩:=hex
      have hex2:∃ y2∈ChB b,Linked y2/\y2≠y1:=by
       by_contra hnone
       refine huniq ⟨y1,hy1,⟨a0,hreach1⟩,fun y hy hly=>?_⟩
       by_contra hy_ne
       exact hnone ⟨y,hy,hly,hy_ne⟩
      obtain ⟨y2,hy2,⟨a2,hreach2⟩,hy21⟩:=hex2
      have ha20:a2=a0:=by
       by_contra hne
       exact funnel_contradiction hy21 hne hreach2 hreach1
      rw [ha20] at hreach2
      have hrem:0<(A \ {a0}).card:=by
       have h1:=le_card_sdiff_add_card A {a0}
       simp only [Finset.card_singleton] at h1
       omega
      obtain ⟨a,ha_sdiff⟩:=Finset.card_pos.mp hrem
      have ha_A:a∈A:=(Finset.mem_sdiff.mp ha_sdiff).1
      have ha_ne:a≠a0:=by simpa using (Finset.mem_sdiff.mp ha_sdiff).2
      refine ⟨a,ha_A,fun y hy x hx hyx=>?_⟩
      by_cases hyy1:y=y1
      · subst hyy1
        exact funnel_contradiction hy21.symm ha_ne ⟨hy1,ha_A,x,hx,hyx⟩ hreach2
      · exact funnel_contradiction hyy1 ha_ne ⟨hy,ha_A,x,hx,hyx⟩ hreach1
    · obtain ⟨a,ha_A⟩:=Finset.card_pos.mp (by omega:0<A.card)
      exact ⟨a,ha_A,fun y hy x hx hyx=>hex ⟨y,hy,⟨a,hy,ha_A,x,hx,hyx⟩⟩⟩
 have short_conn:∀ {a x y},a∈A->x∈ChA a->y∈ChB b ->
   G.Adj x y \/
   (∃ w:V,G.Adj x w/\G.Adj w y/\w≠u/\w≠v/\w∉A/\w∉B) \/
   (∃ x'∈ChA a,G.Adj x' y) \/
   (∃ y'∈ChB b,G.Adj x y'):=by
  intro a x y ha hx hy
  have hpx:=chA_props ha hx
  have hpy:=chB_props hb_B hy
  have hxy_ne:x≠y:=fun h=>chA_chB_b_disj ha hx (h▸hy)
  rcases exists_short_path hxy_ne (hdiam x y) with h1|⟨w,hxw,hwy⟩ |
   ⟨p,q,hxp,hpq,hqy,hpx_ne,hpy_ne,hqx_ne,hqy_ne,hpq_ne⟩
  · exact Or.inl h1
  ·
    refine Or.inr (Or.inl ⟨w,hxw,hwy,?_,?_,?_,?_⟩)
    · rintro rfl; exact hpy.2.2.2.2.2.1 hwy
    · rintro rfl; exact hpy.2.2.2.2.2.2 hwy
    · intro hwA; exact chB_b_not_adj_A hy hwA hwy
    · intro hwB
      have hwb:w=b:=(chB_unique hb_B hwB hy hwy).symm
      exact chA_not_adj_b ha hx (hwb▸hxw.symm)
  ·
    by_cases hpa:p=a
    · rw [hpa] at hpq
      have hq_chA:q∈ChA a:=by
       refine Finset.mem_sdiff.mpr ⟨(mNb G a q).mpr hpq,?_⟩
       intro hq_in
       rcases Finset.mem_insert.mp hq_in with rfl|hqA
       · exact hpy.2.2.2.2.2.1 hqy
       · exact chB_b_not_adj_A hy hqA hqy
      exact Or.inr (Or.inr (Or.inl ⟨q,hq_chA,hqy⟩))
    · by_cases hqb:q=b
      · rw [hqb] at hpq
        have hp_chB:p∈ChB b:=by
         refine Finset.mem_sdiff.mpr ⟨(mNb G b p).mpr hpq.symm,?_⟩
         intro hp_in
         rcases Finset.mem_insert.mp hp_in with rfl|hpB
         · exact hpx.2.2.2.2.2.2 hxp.symm
         · exact chA_not_adj_bhat ha hx hpB hpq.symm hxp.symm
        exact Or.inr (Or.inr (Or.inr ⟨p,hp_chB,hxp⟩))
      ·
        exfalso
        have hau:G.Adj u a:=(mem_A.mp ha).1
        have hvb:G.Adj v b:=(mem_B.mp hb_B).1
        have hpu:p≠u:=fun h=>hpx.2.2.2.2.2.1 (h▸hxp.symm)
        have hpv:p≠v:=fun h=>hpx.2.2.2.2.2.2 (h▸hxp.symm)
        have hpb:p≠b:=fun h=>chA_not_adj_b ha hx (h▸hxp.symm)
        have hqu:q≠u:=fun h=>hpy.2.2.2.2.2.1 (h▸hqy)
        have hqv:q≠v:=fun h=>hpy.2.2.2.2.2.2 (h▸hqy)
        have hqa:q≠a:=fun h=>chB_b_not_adj_A hy ha (h▸hqy)
        have hub:u≠b:=(mem_B.mp hb_B).2.symm
        have hva:v≠a:=(mem_A.mp ha).2.symm
        have hab:a≠b:=fun h=>AB_disj ha (h▸hb_B)
        have hay:a≠y:=fun h=>hpy.2.2.2.1 (h▸ha)
        have hbx:b≠x:=fun h=>hpx.2.2.2.2.1 (h▸hb_B)
        refine hno8 (e8 hau hpx.1 hxp hpq hqy hpy.1.symm
         hvb.symm huv.symm ?_)
        simp [hau.ne,hpx.2.1.symm,hpu.symm,hqu.symm,hpy.2.1.symm,hub,huv_ne,
         hpx.1.ne,Ne.symm hpa,hqa.symm,hay,hab,hva.symm,
         hpx_ne.symm,hqx_ne.symm,hxy_ne,hbx.symm,hpx.2.2.1,
         hpq_ne,hpy_ne,hpb,hpv,
         hqy_ne,hqb,hqv,
         hpy.1.ne.symm,hpy.2.2.1,hvb.ne.symm]
 have exists_chA_not_adj:∀ {a y0},a∈A->y0∈ChB b->∃ x∈ChA a,¬ G.Adj y0 x:=by
  intro a y0 ha hy0
  have hpy0:=chB_props hb_B hy0
  have hay0:a≠y0:=fun h=>hpy0.2.2.2.1 (h▸ha)
  have hinter_le:(ChA a ∩ nbh G y0).card<=1:=by
   refine Finset.card_le_one.mpr ?_
   intro x1 hx1 x2 hx2
   simp only [Finset.mem_inter,mNb] at hx1 hx2
   exact eq_of_common_neighbors hno4 hay0 (chA_props ha hx1.1).1 hx1.2
    (chA_props ha hx2.1).1 hx2.2
  have hrem_pos:0<(ChA a \ (ChA a ∩ nbh G y0)).card:=by
   have h1:=le_card_sdiff_add_card (ChA a) (ChA a ∩ nbh G y0)
   have h2:=hChA_card ha
   omega
  obtain ⟨x,hx_sdiff⟩:=Finset.card_pos.mp hrem_pos
  refine ⟨x,(Finset.mem_sdiff.mp hx_sdiff).1,fun h=>?_⟩
  exact (Finset.mem_sdiff.mp hx_sdiff).2
   (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx_sdiff).1,(mNb G y0 x).mpr h⟩)
 by_cases hpar:∃ bhat∈B,G.Adj b bhat
 ·
   obtain ⟨bhat,hbhat_B,hbbhat⟩:=hpar
   have no_common_outer:∀ {a x y w},a∈A->x∈ChA a->y∈ChB b ->
     G.Adj x w->G.Adj w y->w≠u->w≠v->w∉A->w∉B->False:=by
    intro a x y w ha hx hy hxw hwy hwu hwv hwA hwB
    have hpx:=chA_props ha hx
    have hpy:=chB_props hb_B hy
    have hau:G.Adj u a:=(mem_A.mp ha).1
    have hvbhat:G.Adj v bhat:=(mem_B.mp hbhat_B).1
    have hxy:x≠y:=fun h=>chA_chB_b_disj ha hx (h▸hy)
    have hxb:x≠b:=fun h=>hpx.2.2.2.2.1 (h▸hb_B)
    have hxbhat:x≠bhat:=fun h=>hpx.2.2.2.2.1 (h▸hbhat_B)
    have hwb:w≠b:=fun h=>hwB (h▸hb_B)
    have hwbhat:w≠bhat:=fun h=>hwB (h▸hbhat_B)
    have hwa:w≠a:=fun h=>hwA (h▸ha)
    have hybhat:y≠bhat:=fun h=>hpy.2.2.2.2.1 (h▸hbhat_B)
    have hya:y≠a:=fun h=>hpy.2.2.2.1 (h▸ha)
    have hba:b≠a:=fun h=>AB_disj ha (h▸hb_B)
    have hbhata:bhat≠a:=fun h=>AB_disj ha (h▸hbhat_B)
    have hbu:b≠u:=(mem_B.mp hb_B).2
    have hbv:b≠v:=(mem_B.mp hb_B).1.ne.symm
    have hbhatu:bhat≠u:=(mem_B.mp hbhat_B).2
    have hva:v≠a:=(mem_A.mp ha).2.symm
    refine hno8 (e8 hxw hwy hpy.1.symm hbbhat hvbhat.symm
     huv.symm hau hpx.1 ?_)
    simp [hxw.ne,hxy,hxb,hxbhat,hpx.2.2.1,hpx.2.1,hpx.1.ne.symm,
     hwy.ne,hwb,hwbhat,hwv,hwu,hwa,
     hpy.1.ne.symm,hybhat,hpy.2.2.1,hpy.2.1,hya,
     hbbhat.ne,hbv,hbu,hba,
     hvbhat.ne.symm,hbhatu,hbhata,
     huv_ne.symm,hva,hau.ne]
   rcases funnel_dichotomy with ⟨y0,hy0,hlink,hy0_uniq⟩|⟨a,ha,hno_edge⟩
   ·
     by_cases htwo:2<=(ChB b).card
     · obtain ⟨a,ha⟩:=Finset.card_pos.mp (by omega:0<A.card)
       obtain ⟨x,hx,hny0x⟩:=exists_chA_not_adj ha hy0
       have hy_rem_pos:0<(ChB b \ {y0}).card:=by
        have h1:=le_card_sdiff_add_card (ChB b) {y0}
        simp only [Finset.card_singleton] at h1
        omega
       obtain ⟨y,hy_sdiff⟩:=Finset.card_pos.mp hy_rem_pos
       have hy:y∈ChB b:=(Finset.mem_sdiff.mp hy_sdiff).1
       have hy_ne:y≠y0:=by simpa using (Finset.mem_sdiff.mp hy_sdiff).2
       rcases short_conn ha hx hy with h1|⟨w,hxw,hwy,hwu,hwv,hwA,hwB⟩ |
        ⟨x',hx',hx'y⟩|⟨y',hy',hxy'⟩
       · exact hy_ne (hy0_uniq y hy ⟨a,hy,ha,x,hx,h1.symm⟩)
       · exact no_common_outer ha hx hy hxw hwy hwu hwv hwA hwB
       · exact hy_ne (hy0_uniq y hy ⟨a,hy,ha,x',hx',hx'y.symm⟩)
       · have hy'eq:y'=y0:=hy0_uniq y' hy' ⟨a,hy',ha,x,hx,hxy'.symm⟩
         exact hny0x (hy'eq▸hxy'.symm)
     · have hone:(ChB b).card=1:=by
        have hpos:=hChB_pos hb_B
        omega
       have hy0_only:∀ y∈ChB b,y=y0:=by
        intro y hy
        by_contra hy_ne
        have hcard:=Finset.card_erase_add_one hy0
        rw [Finset.erase_eq,hone] at hcard
        have hy_out:y∈ChB b \ {y0} :=
         Finset.mem_sdiff.mpr ⟨hy,by simpa using hy_ne⟩
        have hempty:ChB b \ {y0}=∅:=Finset.card_eq_zero.mp (by omega)
        rw [hempty] at hy_out
        simp at hy_out
       obtain ⟨a0,hreach⟩:=hlink
       obtain ⟨_,ha0,x0,hx0,hy0x0⟩:=hreach
       obtain ⟨x1,hx1,hnx1⟩:=exists_chA_not_adj ha0 hy0
       have hpx0:=chA_props ha0 hx0
       have hpx1:=chA_props ha0 hx1
       have hpy0:=chB_props hb_B hy0
       have hx1bhat:x1≠bhat:=fun h=>hpx1.2.2.2.2.1 (h▸hbhat_B)
       rcases exists_short_path hx1bhat (hdiam x1 bhat) with hdir|⟨w,hx1w,hwb⟩ |
        ⟨p,q,hxp,hpq,hqb,hpx1ne,hpbhat,hqx1,hqbhat,hpqne⟩
       · exact (chA_not_adj_bhat ha0 hx1 hbhat_B hbbhat hdir.symm).elim
       ·
         refine hno8 (e8 hy0x0 hpx0.1.symm hpx1.1 hx1w hwb
          (mem_B.mp hbhat_B).1.symm (mem_B.mp hb_B).1 hpy0.1 ?_)
         have hy0a0:y0≠a0:=fun h=>hpy0.2.2.2.1 (h▸ha0)
         have hy0x1:y0≠x1:=fun h=>chA_chB_b_disj ha0 hx1 (h.symm▸hy0)
         have hy0w:y0≠w:=fun h=>hnx1 (h.symm▸hx1w.symm)
         have hy0bhat:y0≠bhat:=fun h=>hpy0.2.2.2.2.1 (h▸hbhat_B)
         have hx0x1:x0≠x1:=fun h=>hnx1 (h.symm▸hy0x0)
         have hx0w:x0≠w:=fun h =>
          chA_not_adj_bhat ha0 hx0 hbhat_B hbbhat (h.symm▸hwb.symm)
         have hx0bhat:x0≠bhat:=fun h=>hpx0.2.2.2.2.1 (h▸hbhat_B)
         have hx0v:x0≠v:=hpx0.2.2.1
         have ha0w:a0≠w:=fun h=>no_edge_AB ha0 hbhat_B (h.symm▸hwb)
         have ha0bhat:a0≠bhat:=fun h=>AB_disj ha0 (h.symm▸hbhat_B)
         have ha0v:a0≠v:=(mem_A.mp ha0).2
         have ha0b:a0≠b:=fun h=>AB_disj ha0 (h.symm▸hb_B)
         have hx1wne:x1≠w:=hx1w.ne
         have hx1v:x1≠v:=hpx1.2.2.1
         have hx1b:x1≠b:=fun h=>hpx1.2.2.2.2.1 (h▸hb_B)
         have hwbhat:w≠bhat:=hwb.ne
         have hwv:w≠v:=fun h=>hpx1.2.2.2.2.2.2 (h▸hx1w.symm)
         have hwb_ne:w≠b:=fun h=>chA_not_adj_b ha0 hx1 (h▸hx1w.symm)
         have hbhatv:bhat≠v:=(mem_B.mp hbhat_B).1.ne.symm
         have hbhatb:bhat≠b:=hbbhat.ne.symm
         have hvb:v≠b:=(mem_B.mp hb_B).1.ne
         simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
          List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
         exact ⟨⟨hy0x0.ne,hy0a0,hy0x1,hy0w,hy0bhat,hpy0.2.2.1,hpy0.1.ne.symm⟩,
          ⟨hpx0.1.ne.symm,hx0x1,hx0w,hx0bhat,hx0v,fun h=>hpx0.2.2.2.2.1 (h▸hb_B)⟩,
          ⟨hpx1.1.ne,ha0w,ha0bhat,ha0v,ha0b⟩,
          ⟨hx1wne,hx1bhat,hx1v,hx1b⟩,
          ⟨hwbhat,hwv,hwb_ne⟩,
          ⟨hbhatv,hbhatb⟩,hvb⟩
       · have hpa0:p≠a0:=by
          intro h
          have hpqa:G.Adj a0 q:=h▸hpq
          have hqch:q∈ChA a0:=by
           refine Finset.mem_sdiff.mpr ⟨(mNb G a0 q).mpr hpqa,?_⟩
           intro hin
           rcases Finset.mem_insert.mp hin with rfl|hqA
           · exact hnotri bhat ⟨hqb,(mem_B.mp hbhat_B).1⟩
           · exact no_edge_AB hqA hbhat_B hqb
          exact chA_not_adj_bhat ha0 hqch hbhat_B hbbhat hqb.symm
         have hpb:p≠b:=fun h=>chA_not_adj_b ha0 hx1 (h▸hxp.symm)
         have hpu:p≠u:=fun h=>hpx1.2.2.2.2.2.1 (h▸hxp.symm)
         have hpv:p≠v:=fun h=>hpx1.2.2.2.2.2.2 (h▸hxp.symm)
         have hqa0:q≠a0:=fun h=>no_edge_AB ha0 hbhat_B (h▸hqb)
         have hqu:q≠u:=fun h=>hnotri bhat ⟨h▸hqb,(mem_B.mp hbhat_B).1⟩
         have ha0bhat:a0≠bhat:=fun h=>AB_disj ha0 (h.symm▸hbhat_B)
         have ha0b:a0≠b:=fun h=>AB_disj ha0 (h.symm▸hb_B)
         have hbhatv:bhat≠v:=(mem_B.mp hbhat_B).1.ne.symm
         have hbhatu:bhat≠u:=(mem_B.mp hbhat_B).2
         have hvb:v≠b:=(mem_B.mp hb_B).1.ne
         have hbu:b≠u:=(mem_B.mp hb_B).2
         have hx1b:x1≠b:=fun h=>hpx1.2.2.2.2.1 (h▸hb_B)
         by_cases hqv:q=v
         · have hpv_edge:G.Adj p v:=hqv▸hpq
           have hvbhat_edge:G.Adj v bhat:=hqv▸hqb
           have hpx0p:p≠x0:=fun h=>hpx0.2.2.2.2.2.2 ((h▸hpv_edge).symm)
           have hpy0p:p≠y0:=fun h=>hnx1 (h▸hxp.symm)
           have hy0a0:y0≠a0:=fun h=>hpy0.2.2.2.1 (h▸ha0)
           have hy0x1:y0≠x1:=fun h=>chA_chB_b_disj ha0 hx1 (h.symm▸hy0)
           have hx1x0:x1≠x0:=fun h=>hnx1 (h.symm▸hy0x0)
           have hx0bhat:x0≠bhat:=fun h=>hpx0.2.2.2.2.1 (h▸hbhat_B)
           have hx0b:x0≠b:=fun h=>hpx0.2.2.2.2.1 (h▸hb_B)
           refine hno8 (e8 hpx1.1 hxp hpv_edge hvbhat_edge hbbhat.symm
            hpy0.1 hy0x0 hpx0.1.symm ?_)
           simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
            List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
           exact ⟨⟨hpx1.1.ne,hpa0.symm,(mem_A.mp ha0).2,ha0bhat,ha0b,hy0a0.symm,hpx0.1.ne⟩,
            ⟨hxp.ne,hpx1.2.2.1,hx1bhat,hx1b,hy0x1.symm,hx1x0⟩,
            ⟨hpv,hpbhat,hpb,hpy0p,hpx0p⟩,
            ⟨hbhatv.symm,hvb,hpy0.2.2.1.symm,hpx0.2.2.1.symm⟩,
            ⟨hbbhat.ne.symm,fun h=>hpy0.2.2.2.2.1 (h.symm▸hbhat_B),hx0bhat.symm⟩,
            ⟨hpy0.1.ne,hx0b.symm⟩,hy0x0.ne⟩
         · have hqbne:q≠b:=by
            intro h
            have hpnb:p∈nbh G b:=(mNb G b p).mpr (h▸hpq).symm
            have hpar_le:(nbh G b ∩ B).card<=1:=by
             refine Finset.card_le_one.mpr ?_
             intro c1 hc1 c2 hc2
             simp only [Finset.mem_inter,mNb] at hc1 hc2
             exact eq_of_common_neighbors hno4 (mem_B.mp hb_B).1.ne (mem_B.mp hc1.2).1 hc1.1
              (mem_B.mp hc2.2).1 hc2.1
            by_cases hpv':p=v
            · exact hpv hpv'
            · by_cases hpB:p∈B
              · have hbhat_inter:bhat∈nbh G b ∩ B :=
                 Finset.mem_inter.mpr ⟨(mNb G b bhat).mpr hbbhat,hbhat_B⟩
                have hp_eq:p=bhat :=
                 (Finset.card_le_one.mp hpar_le) p
                  (Finset.mem_inter.mpr ⟨hpnb,hpB⟩) bhat hbhat_inter
                exact hpbhat hp_eq
              · have hpch:p∈ChB b:=by
                 refine Finset.mem_sdiff.mpr ⟨hpnb,?_⟩
                 intro hin
                 rcases Finset.mem_insert.mp hin with rfl|hpB'
                 · exact hpv' rfl
                 · exact hpB hpB'
                exact hnx1 ((hy0_only p hpch)▸hxp.symm)
           refine hno8 (e8 hpx1.1 hxp hpq hqb hbbhat.symm
            (mem_B.mp hb_B).1.symm huv.symm (mem_A.mp ha0).1 ?_)
           simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
            List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
           exact ⟨⟨hpx1.1.ne,hpa0.symm,hqa0.symm,ha0bhat,ha0b,(mem_A.mp ha0).2,
             (mem_A.mp ha0).1.ne.symm⟩,
            ⟨hxp.ne,hqx1.symm,hx1bhat,hx1b,hpx1.2.2.1,hpx1.2.1⟩,
            ⟨hpqne,hpbhat,hpb,hpv,hpu⟩,
            ⟨hqbhat,hqbne,hqv,hqu⟩,
            ⟨hbbhat.ne.symm,hbhatv,hbhatu⟩,
            ⟨hvb.symm,hbu⟩,huv.ne.symm⟩
   ·
     obtain ⟨x,hx⟩:=Finset.card_pos.mp (by have:=hChA_card ha; omega:0<(ChA a).card)
     obtain ⟨y,hy⟩:=Finset.card_pos.mp (hChB_pos hb_B)
     rcases short_conn ha hx hy with h1|⟨w,hxw,hwy,hwu,hwv,hwA,hwB⟩ |
      ⟨x',hx',hx'y⟩|⟨y',hy',hxy'⟩
     · exact hno_edge y hy x hx h1.symm
     · exact no_common_outer ha hx hy hxw hwy hwu hwv hwA hwB
     · exact hno_edge y hy x' hx' hx'y.symm
     · exact hno_edge y' hy' x hx hxy'.symm
 ·
   have hnopar:∀ bhat∈B,¬ G.Adj b bhat:=fun bhat hbhat h=>hpar ⟨bhat,hbhat,h⟩
   have hChB_b_2:2<=(ChB b).card:=hChB_card_nopar hb_B hnopar
   rcases funnel_dichotomy with ⟨y0,hy0,hlink,hy0_uniq⟩|⟨a,ha,hno_edge⟩
   ·
     have hChB_b_3:3<=(ChB b).card:=by
      by_contra hsmall
      have htwo:(ChB b).card=2:=by omega
      have hrem:(ChB b \ {y0}).card=1:=by
       have hcard:=Finset.card_erase_add_one hy0
       rw [Finset.erase_eq,htwo] at hcard
       omega
      obtain ⟨y1,hy1uniq⟩:=Finset.card_eq_one.mp hrem
      have hy1mem:y1∈ChB b \ {y0}:=by simp [hy1uniq]
      have hy1:y1∈ChB b:=(Finset.mem_sdiff.mp hy1mem).1
      have hy1_ne:y1≠y0:=by simpa using (Finset.mem_sdiff.mp hy1mem).2
      obtain ⟨a0,hreach⟩:=hlink
      obtain ⟨_,ha0,x0,hx0,hy0x0⟩:=hreach
      have outer:∀ {a x},a∈A->x∈ChA a->¬ G.Adj y0 x ->
        ∃ w,G.Adj x w/\G.Adj w y1/\w≠u/\w≠v/\w∉A/\w∉B /\
         ∀ a'∈A,¬ G.Adj a' w:=by
       intro a x ha hx hny0x
       have hny1:¬ G.Adj y1 x:=fun h =>
        hy1_ne (hy0_uniq y1 hy1 ⟨a,hy1,ha,x,hx,h⟩)
       rcases short_conn ha hx hy1 with hdir|⟨w,hxw,hwy,hwu,hwv,hwA,hwB⟩ |
        ⟨x',hx',hx'y⟩|⟨y',hy',hxy'⟩
       · exact (hny1 hdir.symm).elim
       · refine ⟨w,hxw,hwy,hwu,hwv,hwA,hwB,?_⟩
         intro a' ha' haw
         have hwch:w∈ChA a':=by
          refine Finset.mem_sdiff.mpr ⟨(mNb G a' w).mpr haw,?_⟩
          simp [hwu,hwA]
         exact hy1_ne (hy0_uniq y1 hy1 ⟨a',hy1,ha',w,hwch,hwy.symm⟩)
       · exact (hy1_ne (hy0_uniq y1 hy1 ⟨a,hy1,ha,x',hx',hx'y.symm⟩)).elim
       · have hy'eq:y'=y0:=hy0_uniq y' hy' ⟨a,hy',ha,x,hx,hxy'.symm⟩
         exact (hny0x (hy'eq▸hxy'.symm)).elim
      have hy0_not_y1:¬ G.Adj y0 y1:=by
       intro hy0y1
       obtain ⟨x1,hx1,hnx1⟩:=exists_chA_not_adj ha0 hy0
       obtain ⟨w,hx1w,hwy1,hwu,hwv,hwA,hwB,_⟩:=outer ha0 hx1 hnx1
       have hpx1:=chA_props ha0 hx1
       have hpy0:=chB_props hb_B hy0
       have hpy1:=chB_props hb_B hy1
       have hpx0:=chA_props ha0 hx0
       refine hno8 (e8 hy0y1 hwy1.symm hx1w.symm hpx1.1.symm
        (mem_A.mp ha0).1.symm huv (mem_B.mp hb_B).1 hpy0.1 ?_)
       have hy0w:y0≠w:=fun h=>hnx1 (h.symm▸hx1w.symm)
       have hy0x1:y0≠x1:=fun h=>chA_chB_b_disj ha0 hx1 (h.symm▸hy0)
       have hy0a0:y0≠a0:=fun h=>hpy0.2.2.2.1 (h▸ha0)
       have hy1w:y1≠w:=hwy1.ne.symm
       have hy1x1:y1≠x1:=fun h=>chA_chB_b_disj ha0 hx1 (h▸hy1)
       have hy1a0:y1≠a0:=fun h=>hpy1.2.2.2.1 (h▸ha0)
       have hwa0:w≠a0:=fun h=>hwA (h.symm▸ha0)
       have hx1b:x1≠b:=fun h=>hpx1.2.2.2.2.1 (h▸hb_B)
       have ha0b:a0≠b:=fun h=>AB_disj ha0 (h▸hb_B)
       have hub:u≠b:=(mem_B.mp hb_B).2.symm
       have hvb:v≠b:=(mem_B.mp hb_B).1.ne
       simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
       exact ⟨⟨hy0y1.ne,hy0w,hy0x1,hy0a0,hpy0.2.1,hpy0.2.2.1,hpy0.1.ne.symm⟩,
        ⟨hy1w,hy1x1,hy1a0,hpy1.2.1,hpy1.2.2.1,hpy1.1.ne.symm⟩,
        ⟨hx1w.ne.symm,hwa0,hwu,hwv,fun h=>hwB (h▸hb_B)⟩,
        ⟨hpx1.1.ne.symm,hpx1.2.1,hpx1.2.2.1,hx1b⟩,
        ⟨(mem_A.mp ha0).1.ne.symm,(mem_A.mp ha0).2,ha0b⟩,
        ⟨huv.ne,hub⟩,hvb⟩
      obtain ⟨x1,hx1,hnx1⟩:=exists_chA_not_adj ha0 hy0
      obtain ⟨w,hx1w,hwy1,hwu,hwv,hwA,hwB,hwall⟩:=outer ha0 hx1 hnx1
      have hArem:0<(A \ {a0}).card:=by
       have h1:=le_card_sdiff_add_card A {a0}
       simp only [Finset.card_singleton] at h1
       omega
      obtain ⟨a2,ha2s⟩:=Finset.card_pos.mp hArem
      have ha2:a2∈A:=(Finset.mem_sdiff.mp ha2s).1
      have ha20:a2≠a0:=by simpa using (Finset.mem_sdiff.mp ha2s).2
      have c8_cross:∀ {x2 w2},x2∈ChA a2->w2≠w ->
        G.Adj x2 w2->G.Adj w2 y1->w2≠u->w2≠v->w2∉A->w2∉B->False:=by
       intro x2 w2 hx2 hw2ne hx2w hwy2 hwu2 hwv2 hwA2 hwB2
       have hpx1:=chA_props ha0 hx1
       have hpx2:=chA_props ha2 hx2
       have hpy1:=chB_props hb_B hy1
       refine hno8 (e8 (mem_A.mp ha0).1 hpx1.1 hx1w hwy1
        hwy2.symm hx2w.symm hpx2.1.symm (mem_A.mp ha2).1.symm ?_)
       have hau0:G.Adj u a0:=(mem_A.mp ha0).1
       have hau2:G.Adj u a2:=(mem_A.mp ha2).1
       have hux2:u≠x2:=hpx2.2.1.symm
       have ha0w:a0≠w:=fun h=>hwA (h.symm▸ha0)
       have ha0y1:a0≠y1:=fun h=>hpy1.2.2.2.1 (h.symm▸ha0)
       have ha0w2:a0≠w2:=fun h=>hwA2 (h.symm▸ha0)
       have ha0x2:a0≠x2:=fun h=>hpx2.2.2.2.1 (h.symm▸ha0)
       have hx1y1:x1≠y1:=fun h=>chA_chB_b_disj ha0 hx1 (h▸hy1)
       have hx1w2:x1≠w2:=fun h =>
        hy1_ne (hy0_uniq y1 hy1 ⟨a0,hy1,ha0,x1,hx1,(h▸hwy2).symm⟩)
       have hx1x2:x1≠x2:=fun h =>
        ha20 ((chA_unique (a1:=a0) (a2:=a2) (x:=x1) ha0 ha2 hx1 (h▸hpx2.1)).symm)
       have hx1a2:x1≠a2:=fun h=>hpx1.2.2.2.1 (h▸ha2)
       have hwx2:w≠x2:=fun h =>
        hy1_ne (hy0_uniq y1 hy1 ⟨a2,hy1,ha2,x2,hx2,(h▸hwy1).symm⟩)
       have hwa2:w≠a2:=fun h=>hwA (h.symm▸ha2)
       have hy1x2:y1≠x2:=fun h=>chA_chB_b_disj ha2 hx2 (h▸hy1)
       have hy1a2:y1≠a2:=fun h=>hpy1.2.2.2.1 (h▸ha2)
       have hw2a2:w2≠a2:=fun h=>hwA2 (h.symm▸ha2)
       simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
       exact ⟨⟨hau0.ne,hpx1.2.1.symm,hwu.symm,hpy1.2.1.symm,hwu2.symm,hux2,hau2.ne⟩,
        ⟨hpx1.1.ne,ha0w,ha0y1,ha0w2,ha0x2,ha20.symm⟩,
        ⟨hx1w.ne,hx1y1,hx1w2,hx1x2,hx1a2⟩,
        ⟨hwy1.ne,hw2ne.symm,hwx2,hwa2⟩,
        ⟨hwy2.ne.symm,hy1x2,hy1a2⟩,
        ⟨hx2w.ne.symm,hw2a2⟩,hpx2.1.ne.symm⟩
      by_cases hhit:∃ x∈ChA a2,G.Adj y0 x
      · obtain ⟨x3,hx3,hx3y0⟩:=hhit
        obtain ⟨x2,hx2,hnx2⟩:=exists_chA_not_adj ha2 hy0
        obtain ⟨w2,hx2w,hw2y,hwu2,hwv2,hwA2,hwB2,_⟩:=outer ha2 hx2 hnx2
        by_cases hw2w:w2=w
        · subst hw2w
          have hpx0:=chA_props ha0 hx0
          have hpx1:=chA_props ha0 hx1
          have hpx2:=chA_props ha2 hx2
          have hpx3:=chA_props ha2 hx3
          have hpy0:=chB_props hb_B hy0
          refine hno8 (e8 hy0x0 hpx0.1.symm hpx1.1 hx1w hx2w.symm
           hpx2.1.symm hpx3.1 hx3y0.symm ?_)
          have hy0a0:y0≠a0:=fun h=>hpy0.2.2.2.1 (h▸ha0)
          have hy0x1:y0≠x1:=fun h=>chA_chB_b_disj ha0 hx1 (h.symm▸hy0)
          have hy0w:y0≠w2:=fun h=>hnx1 (h.symm▸hx1w.symm)
          have hy0x2:y0≠x2:=fun h=>chA_chB_b_disj ha2 hx2 (h▸hy0)
          have hy0a2:y0≠a2:=fun h=>hpy0.2.2.2.1 (h▸ha2)
          have hx0x1:x0≠x1:=fun h=>hnx1 (h.symm▸hy0x0)
          have hx0w:x0≠w2:=fun h =>
           hy1_ne (hy0_uniq y1 hy1 ⟨a0,hy1,ha0,x0,hx0,(h.symm▸hw2y).symm⟩)
          have hx0x2:x0≠x2:=fun h =>
           ha20 ((chA_unique (a1:=a0) (a2:=a2) (x:=x0) ha0 ha2 hx0 (h▸hpx2.1)).symm)
          have hx0a2:x0≠a2:=fun h=>hpx0.2.2.2.1 (h▸ha2)
          have hx0x3:x0≠x3:=fun h =>
           ha20 ((chA_unique (a1:=a0) (a2:=a2) (x:=x0) ha0 ha2 hx0 (h▸hpx3.1)).symm)
          have ha0w:a0≠w2:=fun h=>hwA2 (h▸ha0)
          have ha0x2:a0≠x2:=fun h=>hpx2.2.2.2.1 (h.symm▸ha0)
          have ha0x3:a0≠x3:=fun h=>hpx3.2.2.2.1 (h.symm▸ha0)
          have hx1w2:x1≠w2:=hx1w.ne
          have hx1x2:x1≠x2:=fun h =>
           ha20 ((chA_unique (a1:=a0) (a2:=a2) (x:=x1) ha0 ha2 hx1 (h▸hpx2.1)).symm)
          have hx1a2:x1≠a2:=fun h=>hpx1.2.2.2.1 (h▸ha2)
          have hx1x3:x1≠x3:=fun h =>
           ha20 ((chA_unique (a1:=a0) (a2:=a2) (x:=x1) ha0 ha2 hx1 (h▸hpx3.1)).symm)
          have hw2x2:w2≠x2:=hx2w.ne.symm
          have hw2a2:w2≠a2:=fun h=>hwA2 (h.symm▸ha2)
          have hw2x3:w2≠x3:=fun h =>
           hy1_ne (hy0_uniq y1 hy1 ⟨a2,hy1,ha2,x3,hx3,(h.symm▸hw2y).symm⟩)
          have hx23:x2≠x3:=fun h=>hnx2 (h.symm▸hx3y0)
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
           List.nodup_nil,and_true,not_false_eq_true,<- ne_eq]
          exact ⟨⟨hy0x0.ne,hy0a0,hy0x1,hy0w,hy0x2,hy0a2,hx3y0.ne⟩,
           ⟨hpx0.1.ne.symm,hx0x1,hx0w,hx0x2,hx0a2,hx0x3⟩,
           ⟨hpx1.1.ne,ha0w,ha0x2,ha20.symm,ha0x3⟩,
           ⟨hx1w2,hx1x2,hx1a2,hx1x3⟩,
           ⟨hw2x2,hw2a2,hw2x3⟩,
           ⟨hpx2.1.ne.symm,hx23⟩,hpx3.1.ne⟩
        · exact c8_cross hx2 hw2w hx2w hw2y hwu2 hwv2 hwA2 hwB2
      · obtain ⟨x2,hx2,x3,hx3,hx23⟩:=exists_two_of_two_le_card (hChA_card ha2)
        have hnx2:¬ G.Adj y0 x2:=fun h=>hhit ⟨x2,hx2,h⟩
        have hnx3:¬ G.Adj y0 x3:=fun h=>hhit ⟨x3,hx3,h⟩
        obtain ⟨w2,hx2w,hw2y,hwu2,hwv2,hwA2,hwB2,_⟩:=outer ha2 hx2 hnx2
        obtain ⟨w3,hx3w,hw3y,hwu3,hwv3,hwA3,hwB3,_⟩:=outer ha2 hx3 hnx3
        have hw23:w2≠w3:=by
         rintro rfl
         have hpx2:=chA_props ha2 hx2
         have hpx3:=chA_props ha2 hx3
         have ha2w:a2≠w2:=fun h=>hwA2 (h.symm▸ha2)
         exact hno4 (e4 hpx2.1.symm hpx3.1 hx3w hx2w.symm
          hx23 ha2w)
        by_cases hw2w:w2=w
        · have hw3w:w3≠w:=fun h=>hw23 (hw2w.trans h.symm)
          exact c8_cross hx3 hw3w hx3w hw3y hwu3 hwv3 hwA3 hwB3
        · exact c8_cross hx2 hw2w hx2w hw2y hwu2 hwv2 hwA2 hwB2
     obtain ⟨a1,ha1,a2,ha2,ha12⟩:=exists_two_of_two_le_card (by omega:2<=A.card)
     obtain ⟨x1,hx1,hny0x1⟩:=exists_chA_not_adj ha1 hy0
     obtain ⟨x2,hx2,hny0x2⟩:=exists_chA_not_adj ha2 hy0
     have hy_rem_2:2<=(ChB b \ {y0}).card:=by
      have h1:=le_card_sdiff_add_card (ChB b) {y0}
      simp only [Finset.card_singleton] at h1
      omega
     obtain ⟨y1,hy1_s,y2,hy2_s,hy12⟩:=exists_two_of_two_le_card hy_rem_2
     have hy1:y1∈ChB b:=(Finset.mem_sdiff.mp hy1_s).1
     have hy1_ne:y1≠y0:=by simpa using (Finset.mem_sdiff.mp hy1_s).2
     have hy2:y2∈ChB b:=(Finset.mem_sdiff.mp hy2_s).1
     have hy2_ne:y2≠y0:=by simpa using (Finset.mem_sdiff.mp hy2_s).2
     have get_w:∀ {ai xi yj},ai∈A->xi∈ChA ai->¬ G.Adj y0 xi ->
       yj∈ChB b->yj≠y0 ->
       ∃ w:V,G.Adj xi w/\G.Adj w yj/\w≠u/\w≠v/\w∉A/\w∉B:=by
      intro ai xi yj hai hxi hny0xi hyj hyj_ne
      rcases short_conn hai hxi hyj with h1|hw|⟨x',hx',hx'y⟩|⟨y',hy',hxy'⟩
      · exact (hyj_ne (hy0_uniq yj hyj ⟨ai,hyj,hai,xi,hxi,h1.symm⟩)).elim
      · exact hw
      · exact (hyj_ne (hy0_uniq yj hyj ⟨ai,hyj,hai,x',hx',hx'y.symm⟩)).elim
      · have hy'eq:y'=y0:=hy0_uniq y' hy' ⟨ai,hy',hai,xi,hxi,hxy'.symm⟩
        exact (hny0xi (hy'eq▸hxy'.symm)).elim
     have hpx1:=chA_props ha1 hx1
     have hpx2:=chA_props ha2 hx2
     have hx12:x1≠x2:=fun h=>ha12 (chA_unique ha1 ha2 hx1 (h▸hpx2.1))
     have common_w:∀ {yj},yj∈ChB b->yj≠y0 ->
       ∃ w:V,G.Adj x1 w/\G.Adj x2 w/\G.Adj w yj/\w∉B:=by
      intro yj hyj hyj_ne
      obtain ⟨w1,hx1w1,hw1y,hw1u,_,hw1A,hw1B⟩:=get_w ha1 hx1 hny0x1 hyj hyj_ne
      obtain ⟨w2,hx2w2,hw2y,hw2u,_,hw2A,_⟩:=get_w ha2 hx2 hny0x2 hyj hyj_ne
      have hw12:w1=w2:=by
       by_contra hne
       have hpy:=chB_props hb_B hyj
       have hau1:G.Adj u a1:=(mem_A.mp ha1).1
       have hau2:G.Adj u a2:=(mem_A.mp ha2).1
       have hx1y:x1≠yj:=fun h=>chA_chB_b_disj ha1 hx1 (h▸hyj)
       have hx2y:x2≠yj:=fun h=>chA_chB_b_disj ha2 hx2 (h▸hyj)
       have hw1x2:w1≠x2:=fun h =>
        hyj_ne (hy0_uniq yj hyj ⟨a2,hyj,ha2,x2,hx2,h▸hw1y.symm⟩)
       have hw2x1:w2≠x1:=fun h =>
        hyj_ne (hy0_uniq yj hyj ⟨a1,hyj,ha1,x1,hx1,h▸hw2y.symm⟩)
       have hx1a2:x1≠a2:=fun h=>hpx1.2.2.2.1 (h▸ha2)
       have hx2a1:x2≠a1:=fun h=>hpx2.2.2.2.1 (h▸ha1)
       have hw1a1:w1≠a1:=fun h=>hw1A (h▸ha1)
       have hw1a2:w1≠a2:=fun h=>hw1A (h▸ha2)
       have hw2a1:w2≠a1:=fun h=>hw2A (h▸ha1)
       have hw2a2:w2≠a2:=fun h=>hw2A (h▸ha2)
       have hya1:yj≠a1:=fun h=>hpy.2.2.2.1 (h▸ha1)
       have hya2:yj≠a2:=fun h=>hpy.2.2.2.1 (h▸ha2)
       refine hno8 (e8 hx1w1 hw1y hw2y.symm hx2w2.symm
        hpx2.1.symm hau2.symm hau1 hpx1.1 ?_)
       simp [hx1w1.ne,hx1y,hw2x1.symm,hx12,hx1a2,hpx1.2.1,hpx1.1.ne.symm,
        hw1y.ne,hne,hw1x2,hw1a2,hw1u,hw1a1,
        hw2y.ne.symm,hx2y.symm,hya2,hpy.2.1,hya1,
        hx2w2.ne.symm,hw2a2,hw2u,hw2a1,
        hpx2.1.ne.symm,hpx2.2.1,hx2a1,
        hau2.ne.symm,ha12.symm,hau1.ne]
      subst hw12
      exact ⟨w1,hx1w1,hx2w2,hw1y,hw1B⟩
     obtain ⟨w1,hx1w1,hx2w1,hw1y1,hw1B⟩:=common_w hy1 hy1_ne
     obtain ⟨w2,hx1w2,hx2w2,hw2y2,_⟩:=common_w hy2 hy2_ne
     have hw12:w1≠w2:=by
      rintro rfl
      have hw1b:w1≠b:=fun h=>hw1B (h▸hb_B)
      exact hw1b (eq_of_common_neighbors hno4 hy12 hw1y1.symm hw2y2.symm
       (chB_props hb_B hy1).1.symm (chB_props hb_B hy2).1.symm)
     exact hw12 (eq_of_common_neighbors hno4 hx12 hx1w1 hx2w1 hx1w2 hx2w2)
   ·
     obtain ⟨x1,hx1,x2,hx2,hx12⟩:=exists_two_of_two_le_card (hChA_card ha)
     obtain ⟨y1,hy1,y2,hy2,hy12⟩:=exists_two_of_two_le_card (by omega:2<=(ChB b).card)
     have get_w:∀ {xi yj},xi∈ChA a->yj∈ChB b ->
       ∃ w:V,G.Adj xi w/\G.Adj w yj/\w≠u/\w≠v/\w∉A/\w∉B:=by
      intro xi yj hxi hyj
      rcases short_conn ha hxi hyj with h1|hw|⟨x',hx',hx'y⟩|⟨y',hy',hxy'⟩
      · exact (hno_edge yj hyj xi hxi h1.symm).elim
      · exact hw
      · exact (hno_edge yj hyj x' hx' hx'y.symm).elim
      · exact (hno_edge y' hy' xi hxi hxy'.symm).elim
     obtain ⟨w1,hx1w1,hw1y1,_,_,hw1A,hw1B⟩:=get_w hx1 hy1
     obtain ⟨w2,hx2w2,hw2y2,_,_,hw2A,hw2B⟩:=get_w hx2 hy2
     have hpx1:=chA_props ha hx1
     have hpx2:=chA_props ha hx2
     have hpy1:=chB_props hb_B hy1
     have hpy2:=chB_props hb_B hy2
     have hw12:w1≠w2:=by
      rintro rfl
      have hw1a:w1≠a:=fun h=>hw1A (h▸ha)
      exact hw1a (eq_of_common_neighbors hno4 hx12 hx1w1 hx2w2 hpx1.1.symm hpx2.1.symm)
     have hw1x2:w1≠x2:=fun h=>hno_edge y1 hy1 x2 hx2 (h▸hw1y1.symm)
     have hw1y2:w1≠y2:=fun h=>hno_edge y2 hy2 x1 hx1 (h▸hx1w1.symm)
     have hw2x1:w2≠x1:=fun h=>hno_edge y2 hy2 x1 hx1 (h▸hw2y2.symm)
     have hw2y1:w2≠y1:=fun h=>hno_edge y1 hy1 x2 hx2 (h▸hx2w2.symm)
     have hx1y1:x1≠y1:=fun h=>chA_chB_b_disj ha hx1 (h▸hy1)
     have hx1y2:x1≠y2:=fun h=>chA_chB_b_disj ha hx1 (h▸hy2)
     have hx2y1:x2≠y1:=fun h=>chA_chB_b_disj ha hx2 (h▸hy1)
     have hx2y2:x2≠y2:=fun h=>chA_chB_b_disj ha hx2 (h▸hy2)
     have hab:a≠b:=fun h=>AB_disj ha (h▸hb_B)
     have haw1:a≠w1:=fun h=>hw1A (h▸ha)
     have haw2:a≠w2:=fun h=>hw2A (h▸ha)
     have hay1:a≠y1:=fun h=>hpy1.2.2.2.1 (h▸ha)
     have hay2:a≠y2:=fun h=>hpy2.2.2.2.1 (h▸ha)
     have hbx1:b≠x1:=fun h=>hpx1.2.2.2.2.1 (h▸hb_B)
     have hbx2:b≠x2:=fun h=>hpx2.2.2.2.2.1 (h▸hb_B)
     have hbw1:b≠w1:=fun h=>hw1B (h▸hb_B)
     have hbw2:b≠w2:=fun h=>hw2B (h▸hb_B)
     refine hno8 (e8 hpx1.1 hx1w1 hw1y1 hpy1.1.symm
      hpy2.1 hw2y2.symm hx2w2.symm hpx2.1.symm ?_)
     simp [hpx1.1.ne,haw1,hay1,hab,hay2,haw2,hpx2.1.ne,
      hx1w1.ne,hx1y1,hbx1.symm,hx1y2,hw2x1.symm,hx12,
      hw1y1.ne,hbw1.symm,hw1y2,hw12,hw1x2,
      hpy1.1.ne.symm,hy12,hw2y1.symm,hx2y1.symm,
      hpy2.1.ne,hbw2,hbx2,
      hw2y2.ne.symm,hx2y2.symm,hx2w2.ne.symm]
private lemma case2_edge_of_degrees
  (hdiam:∀ x y:V,G.edist x y<=3)
  (hno4:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4)
  (hno8:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=8)
  {u v:V} (huv:G.Adj u v)
  (hdu:3<=G.degree u) (hdv:3<=G.degree v)
  (hdegA:∀ x:V,G.Adj u x->x≠v->3<=G.degree x)
  (hdegB:∀ x:V,G.Adj v x->x≠u->3<=G.degree x)
  (hdegASwap:∀ x:V,G.Adj v x->x≠u->3<=G.degree x)
  (hdegBSwap:∀ x:V,G.Adj u x->x≠v->3<=G.degree x)
  (hnotri:∀ t:V,¬ (G.Adj u t/\G.Adj v t)) :
  False:=by
 have:Nonempty V:=⟨u⟩
 set A:Finset V:=nbh G u \ {v}
 set B:Finset V:=nbh G v \ {u}
 let ChA:V->Finset V:=fun a=>nbh G a \ insert u A
 let ChB:V->Finset V:=fun b=>nbh G b \ insert v B
 let BridgeLabel:V->V->Prop:=fun a b =>
  a∈A/\b∈B/\∃ z:V,z∈ChA a/\z∈ChB b
 have mem_A:∀ {a},a∈A <-> G.Adj u a/\a≠v:=by intro a; simp [A,mNb]
 have mem_B:∀ {b},b∈B <-> G.Adj v b/\b≠u:=by intro b; simp [B,mNb]
 have AB_disj:∀ {x},x∈A->x∉B:=fun hxA hxB =>
  hnotri _ ⟨(mem_A.mp hxA).1,(mem_B.mp hxB).1⟩
 have hshare:∀ a1 b1 a2 b2,BridgeLabel a1 b1->BridgeLabel a2 b2->a1=a2\/b1=b2:=by
  intro a1 b1 a2 b2 ⟨ha1,hb1,z1,hz1A,hz1B⟩ ⟨ha2,hb2,z2,hz2A,hz2B⟩
  by_contra h
  have ha12:a1≠a2:=fun h'=>h (Or.inl h')
  have hb12:b1≠b2:=fun h'=>h (Or.inr h')
  have ha1z1:G.Adj a1 z1:=(mNb G a1 z1).mp (Finset.mem_sdiff.mp hz1A).1
  have hb1z1:G.Adj b1 z1:=(mNb G b1 z1).mp (Finset.mem_sdiff.mp hz1B).1
  have ha2z2:G.Adj a2 z2:=(mNb G a2 z2).mp (Finset.mem_sdiff.mp hz2A).1
  have hb2z2:G.Adj b2 z2:=(mNb G b2 z2).mp (Finset.mem_sdiff.mp hz2B).1
  have hz1_notA:z1≠u/\z1∉A:=by simpa using (Finset.mem_sdiff.mp hz1A).2
  have hz1_notB:z1≠v/\z1∉B:=by simpa using (Finset.mem_sdiff.mp hz1B).2
  have hz2_notA:z2≠u/\z2∉A:=by simpa using (Finset.mem_sdiff.mp hz2A).2
  have hz2_notB:z2≠v/\z2∉B:=by simpa using (Finset.mem_sdiff.mp hz2B).2
  have hz12:z1≠z2:=by
   rintro rfl
   exact ha12 (eq_of_common_neighbors hno4 hz1_notA.1.symm
    (mem_A.mp ha1).1 ha1z1.symm (mem_A.mp ha2).1 ha2z2.symm)
  have hau1:G.Adj u a1:=(mem_A.mp ha1).1
  have hau2:G.Adj u a2:=(mem_A.mp ha2).1
  have hvb1:G.Adj v b1:=(mem_B.mp hb1).1
  have hvb2:G.Adj v b2:=(mem_B.mp hb2).1
  refine hno8 (e8 hau1 ha1z1 hb1z1.symm hvb1.symm
   hvb2 hb2z2 ha2z2.symm hau2.symm ?_)
  have ha1b1:a1≠b1:=fun heq=>AB_disj ha1 (heq▸hb1)
  have ha1b2:a1≠b2:=fun heq=>AB_disj ha1 (heq▸hb2)
  have ha2b1:a2≠b1:=fun heq=>AB_disj ha2 (heq▸hb1)
  have ha2b2:a2≠b2:=fun heq=>AB_disj ha2 (heq▸hb2)
  have hz1a2:z1≠a2:=fun heq=>hz1_notA.2 (heq▸ha2)
  have hz1b2:z1≠b2:=fun heq=>hz1_notB.2 (heq▸hb2)
  have hz2a1:z2≠a1:=fun heq=>hz2_notA.2 (heq▸ha1)
  have hz2b1:z2≠b1:=fun heq=>hz2_notB.2 (heq▸hb1)
  simp [hau1.ne,hz1_notA.1.symm,(mem_B.mp hb1).2.symm,huv.ne,(mem_B.mp hb2).2.symm,
   hz2_notA.1.symm,hau2.ne,
   ha1z1.ne,ha1b1,(mem_A.mp ha1).2,ha1b2,hz2a1.symm,ha12,
   hb1z1.ne.symm,hz1_notB.1,hz1b2,hz12,hz1a2,
   hvb1.ne.symm,hb12,hz2b1.symm,ha2b1.symm,
   hvb2.ne,hz2_notB.1.symm,(mem_A.mp ha2).2.symm,
   hb2z2.ne,ha2b2.symm,ha2z2.ne.symm]
 have hA_pos:0<A.card:=by
  have h1:(nbh G u).card<=A.card+({v}:Finset V).card :=
   le_card_sdiff_add_card (nbh G u) {v}
  have h2:3<=(nbh G u).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdu
  simp only [Finset.card_singleton] at h1
  omega
 have hB_pos:0<B.card:=by
  have h1:(nbh G v).card<=B.card+({u}:Finset V).card :=
   le_card_sdiff_add_card (nbh G v) {u}
  have h2:3<=(nbh G v).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdv
  simp only [Finset.card_singleton] at h1
  omega
 have hduSwap:3<=G.degree v:=hdv
 have hdvSwap:3<=G.degree u:=hdu
 rcases star_of_pairwise_share_coord BridgeLabel hshare with ⟨a0,ha0⟩|⟨b0,hb0⟩
 ·
   by_cases ha0A:a0∈A
   · exact case2_oriented hdiam hno4 hno8 huv.symm hduSwap hdvSwap
      hdegASwap hdegBSwap
      (fun t ⟨hvt,hut⟩=>hnotri t ⟨hut,hvt⟩) a0 ha0A
      (fun b hb a ha z hzB hzA=>ha0 a b ⟨ha,hb,z,hzA,hzB⟩)
   ·
     obtain ⟨astar,hastar⟩:=Finset.card_pos.mp hA_pos
     exact case2_oriented hdiam hno4 hno8 huv.symm hduSwap hdvSwap
      hdegASwap hdegBSwap
      (fun t ⟨hvt,hut⟩=>hnotri t ⟨hut,hvt⟩) astar hastar
      (fun b hb a ha z hzB hzA=>(ha0A (ha0 a b ⟨ha,hb,z,hzA,hzB⟩▸ha)).elim)
 ·
   by_cases hb0B:b0∈B
   · exact case2_oriented hdiam hno4 hno8 huv hdu hdv hdegA hdegB hnotri b0 hb0B
      (fun a ha b hb z hzA hzB=>hb0 a b ⟨ha,hb,z,hzA,hzB⟩)
   ·
     obtain ⟨bstar,hbstar⟩:=Finset.card_pos.mp hB_pos
     exact case2_oriented hdiam hno4 hno8 huv hdu hdv hdegA hdegB hnotri bstar hbstar
      (fun a ha b hb z hzA hzB=>(hb0B (hb0 a b ⟨ha,hb,z,hzA,hzB⟩▸hb)).elim)
private lemma case2_edge_not_in_triangle
  (hdiam:∀ x y:V,G.edist x y<=3)
  (hno4:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4)
  (hno8:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=8)
  {u v:V} (huv:G.Adj u v)
  (hdu:3<=G.degree u) (hdv:3<=G.degree v)
  (hside:∀ x:V,(G.Adj u x/\x≠v)\/(G.Adj v x/\x≠u)->4<=G.degree x)
  (hnotri:∀ t:V,¬ (G.Adj u t/\G.Adj v t)) :
  False:=by
 exact case2_edge_of_degrees hdiam hno4 hno8 huv hdu hdv
  (fun x hx hne=>by
   have h4:4<=G.degree x:=hside x (Or.inl ⟨hx,hne⟩)
   omega)
  (fun x hx hne=>by
   have h4:4<=G.degree x:=hside x (Or.inr ⟨hx,hne⟩)
   omega)
  (fun x hx hne=>by
   have h4:4<=G.degree x:=hside x (Or.inr ⟨hx,hne⟩)
   omega)
  (fun x hx hne=>by
   have h4:4<=G.degree x:=hside x (Or.inl ⟨hx,hne⟩)
   omega)
  hnotri
end Case2
section MainTheorems
variable {V:Type*} [Fintype V]
theorem cyc48
  (G:SimpleGraph V) [DecidableRel G.Adj]
  (hmin:G.minDegree >= 4)
  (hdiam:∀ u v:V,G.edist u v<=3) :
  ∃ (v:V) (c:G.Walk v v),c.IsCycle/\(c.length=4\/c.length=8):=by
 classical
 have hne:Nonempty V:=by
  by_contra h
  have:IsEmpty V:=not_nonempty_iff.mp h
  have h0:G.minDegree=0:=by simp [SimpleGraph.minDegree]
  omega
 have hdeg:∀ v:V,4<=G.degree v:=fun v=>le_trans hmin (G.minDegree_le_degree v)
 by_contra hno
 have hno4:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4:=by
  rintro ⟨v,c,hc,hlen⟩
  exact hno ⟨v,c,hc,Or.inl hlen⟩
 have hno8:¬ ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=8:=by
  rintro ⟨v,c,hc,hlen⟩
  exact hno ⟨v,c,hc,Or.inr hlen⟩
 by_cases htri:∀ u v:V,G.Adj u v->∃ t:V,G.Adj u t/\G.Adj v t
 · exact case1_all_edges_in_triangle hdeg hdiam hno4 hno8 htri
 · have hex:∃ u v:V,G.Adj u v/\∀ t:V,¬ (G.Adj u t/\G.Adj v t):=by
    by_contra h
    apply htri
    intro u v huv
    by_contra ht
    exact h ⟨u,v,huv,fun t h'=>ht ⟨t,h'⟩⟩
   obtain ⟨u,v,huv,hnotri⟩:=hex
   exact case2_edge_not_in_triangle hdiam hno4 hno8 huv
    (by have h4:=hdeg u; omega) (by have h4:=hdeg v; omega) (fun x _=>hdeg x) hnotri
theorem exists_cycle_four_or_eight_of_two_partner_sides
  (G:SimpleGraph V) [DecidableRel G.Adj]
  (hdiam:∀ x y:V,G.edist x y<=3)
  {u v:V} (huv:G.Adj u v)
  (hdu:3<=G.degree u) (hdv:3<=G.degree v)
  (hdegA:∀ x:V,G.Adj u x->x≠v->3<=G.degree x)
  (hdegB:∀ x:V,G.Adj v x->x≠u->3<=G.degree x)
  (hnotri:∀ t:V,¬ (G.Adj u t/\G.Adj v t)) :
  ∃ (w:V) (c:G.Walk w w),c.IsCycle/\(c.length=4\/c.length=8):=by
 classical
 by_contra hno
 have hno4:¬ ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4:=by
  rintro ⟨w,c,hc,hlen⟩
  exact hno ⟨w,c,hc,Or.inl hlen⟩
 have hno8:¬ ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=8:=by
  rintro ⟨w,c,hc,hlen⟩
  exact hno ⟨w,c,hc,Or.inr hlen⟩
 exact case2_edge_of_degrees hdiam hno4 hno8 huv hdu hdv hdegA hdegB hdegB hdegA hnotri
end MainTheorems
theorem c4_of_degree_three_triangulated
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {x:V}
  (hdeg:G.degree x=3)
  (htri:∀ ⦃u v:V⦄,G.Adj u v->∃ t:V,G.Adj u t/\G.Adj v t) :
  ∃ (v:V) (c:G.Walk v v),c.IsCycle/\c.length=4:=by
 classical
 have hcard:(nbh G x).card=3:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
 obtain ⟨n1,hn1⟩:=Finset.card_pos.mp (by omega:0<(nbh G x).card)
 obtain ⟨n2,hn2,hn21⟩ :=
  Finset.exists_mem_ne (by omega:1<(nbh G x).card) n1
 have hn2e:n2∈(nbh G x).erase n1:=Finset.mem_erase.mpr ⟨hn21,hn2⟩
 have hrest:0<(((nbh G x).erase n1).erase n2).card:=by
  rw [Finset.card_erase_of_mem hn2e,Finset.card_erase_of_mem hn1]
  omega
 obtain ⟨n3,hn3⟩:=Finset.card_pos.mp hrest
 have hn3e:=Finset.mem_of_mem_erase hn3
 have hn3m:=Finset.mem_of_mem_erase hn3e
 have hx1:G.Adj x n1:=(mNb G x n1).mp hn1
 have hx2:G.Adj x n2:=(mNb G x n2).mp hn2
 have hx3:G.Adj x n3:=(mNb G x n3).mp hn3m
 have h12:n1≠n2:=hn21.symm
 have h13:n1≠n3:=((Finset.mem_erase.mp hn3e).1).symm
 have h23:n2≠n3:=((Finset.mem_erase.mp hn3).1).symm
 have honly:({n1,n2,n3}:Finset V)=nbh G x:=by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hn1
    · exact hn2
    · exact hn3m
  · have hcard3:({n1,n2,n3}:Finset V).card=3:=by
     have h1_out:n1∉({n2,n3}:Finset V):=by simp [h12,h13]
     have h2_out:n2∉({n3}:Finset V):=by simp [h23]
     rw [Finset.card_insert_of_notMem h1_out,Finset.card_insert_of_notMem h2_out,
      Finset.card_singleton]
    omega
 obtain ⟨p,hxp,h1p⟩:=htri hx1
 have hp_mem:p∈({n1,n2,n3}:Finset V):=by
  rw [honly]
  exact (mNb G x p).mpr hxp
 have hp_ne:p≠n1:=h1p.ne.symm
 simp only [Finset.mem_insert,Finset.mem_singleton] at hp_mem
 rcases hp_mem with hp|hp|hp
 · exact (hp_ne hp).elim
 · have h12e:G.Adj n1 n2:=by simpa [hp] using h1p
   obtain ⟨q,hxq,h3q⟩:=htri hx3
   have hq_mem:q∈({n1,n2,n3}:Finset V):=by
    rw [honly]
    exact (mNb G x q).mpr hxq
   have hq_ne:q≠n3:=h3q.ne.symm
   simp only [Finset.mem_insert,Finset.mem_singleton] at hq_mem
   rcases hq_mem with hq|hq|hq
   · have h31:G.Adj n3 n1:=by simpa [hq] using h3q
     exact e4 h12e hx2.symm hx3 h31 hx1.ne.symm h23
   · have h32:G.Adj n3 n2:=by simpa [hq] using h3q
     exact e4 h12e h32.symm hx3.symm hx1 h13 hx2.ne.symm
   · exact (hq_ne hq).elim
 · have h13e:G.Adj n1 n3:=by simpa [hp] using h1p
   obtain ⟨q,hxq,h2q⟩:=htri hx2
   have hq_mem:q∈({n1,n2,n3}:Finset V):=by
    rw [honly]
    exact (mNb G x q).mpr hxq
   have hq_ne:q≠n2:=h2q.ne.symm
   simp only [Finset.mem_insert,Finset.mem_singleton] at hq_mem
   rcases hq_mem with hq|hq|hq
   · have h21:G.Adj n2 n1:=by simpa [hq] using h2q
     exact e4 h21.symm hx2.symm hx3 h13e.symm hx1.ne.symm h23
   · exact (hq_ne hq).elim
   · have h2n3:G.Adj n2 n3:=by simpa [hq] using h2q
     exact e4 h13e h2n3.symm hx2.symm hx1 h12 hx3.ne.symm
private lemma exists_pow_two_between (s:ℕ) (hs:1<=s) :
  ∃ k:ℕ,s<=2^k/\2^k<=2*s:=by
 let k:=(2*s).log2
 have hpos:2*s≠0:=by omega
 obtain ⟨hle,hlt⟩:=(Nat.log2_eq_iff (n:=2*s) (k:=k) hpos).mp rfl
 refine ⟨k,?_,hle⟩
 by_contra hlt_k
 have hlt_s:2^k<s:=Nat.lt_of_not_ge hlt_k
 have hleft:2*2^k<2*s:=Nat.mul_lt_mul_of_pos_left hlt_s (by decide:0<2)
 have hright:2*s<2*2^k:=by simpa [Nat.pow_succ,Nat.mul_comm] using hlt
 omega
private lemma claw_false {V:Type} {G:SimpleGraph V}
  (hclaw:∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c ->
   a≠b->a≠c->b≠c->G.Adj a b\/G.Adj a c\/G.Adj b c)
  {v a b c:V} (hva:G.Adj v a) (hvb:G.Adj v b) (hvc:G.Adj v c)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hnab:¬ G.Adj a b) (hnac:¬ G.Adj a c) (hnbc:¬ G.Adj b c):False:=by
 rcases hclaw v a b c hva hvb hvc hab hac hbc with h|h|h
 · exact hnab h
 · exact hnac h
 · exact hnbc h
private lemma c4_of_claw_free_degree_ge_five {V:Type} {G:SimpleGraph V}
  [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hclaw:∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c ->
   a≠b->a≠c->b≠c->G.Adj a b\/G.Adj a c\/G.Adj b c)
  {v:V} (hdeg:5<=G.degree v) :
  ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4:=by
 let S:=nbh G v
 have hcard:S.card=G.degree v:=by simp [S,SimpleGraph.card_neighborFinset_eq_degree]
 have h5:5<=S.card:=by omega
 have hvS:∀ {x},x∈S->G.Adj v x:=fun {x} hx=>(mNb G v x).mp hx
 by_cases htwo:∃ x∈S,∃ y∈S,∃ z∈S,y≠z/\G.Adj x y/\G.Adj x z
 · obtain ⟨x,hx,y,hy,z,hz,hyz,hxy,hxz⟩:=htwo
   exact e4 (hvS hy) hxy.symm hxz (hvS hz).symm
    (hvS hx).ne hyz
 · have hle1:∀ x∈S,(S.filter (G.Adj x)).card<=1:=by
    intro x hx
    by_contra hge
    have hpos:0<(S.filter (G.Adj x)).card:=by omega
    obtain ⟨y,hy⟩:=Finset.card_pos.mp hpos
    have hyS:y∈S:=(Finset.mem_filter.mp hy).1
    have hxy:G.Adj x y:=(Finset.mem_filter.mp hy).2
    have hlt:1<(S.filter (G.Adj x)).card:=by omega
    obtain ⟨z,hz,hzy⟩:=Finset.exists_mem_ne hlt y
    have hzS:z∈S:=(Finset.mem_filter.mp hz).1
    have hxz:G.Adj x z:=(Finset.mem_filter.mp hz).2
    exact htwo ⟨x,hx,y,hyS,z,hzS,hzy.symm,hxy,hxz⟩
   obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<S.card)
   have hx_out:x∉S.filter (G.Adj x):=by
    intro hxF
    exact G.irrefl (v:=x) (Finset.mem_filter.mp hxF).2
   let T1:=insert x (S.filter (G.Adj x))
   have hT1sub:T1⊆S:=by
    intro t ht
    dsimp [T1] at ht
    simp only [Finset.mem_insert,Finset.mem_filter] at ht
    rcases ht with rfl|⟨htS,_⟩
    · exact hx
    · exact htS
   have hT1card:T1.card<=2:=by
    rw [Finset.card_insert_of_notMem hx_out]
    have:=hle1 x hx
    omega
   have hsplit1:(S \ T1).card+T1.card=S.card :=
    Finset.card_sdiff_add_card_eq_card hT1sub
   have hS1:3<=(S \ T1).card:=by omega
   obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<(S \ T1).card)
   have hyS:y∈S:=(Finset.mem_sdiff.mp hy).1
   have hyx:y≠x:=by
    intro h
    exact (Finset.mem_sdiff.mp hy).2 (h▸Finset.mem_insert_self x _)
   have hnxy:¬ G.Adj x y:=by
    intro h
    exact (Finset.mem_sdiff.mp hy).2
     (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS,h⟩))
   have hy_out:y∉S.filter (G.Adj y):=by
    intro hyF
    exact G.irrefl (v:=y) (Finset.mem_filter.mp hyF).2
   let Ny:=S.filter (G.Adj y)
   let T2:=insert y Ny ∪ T1
   have hT2card:T2.card<=4:=by
    dsimp [T2,Ny]
    have hunion:=Finset.card_union_le (insert y (S.filter (G.Adj y))) T1
    have hIy:(insert y (S.filter (G.Adj y))).card<=2:=by
     rw [Finset.card_insert_of_notMem hy_out]
     have:=hle1 y hyS
     omega
    omega
   have hT2sub:T2⊆S:=by
    intro t ht
    dsimp [T2,Ny] at ht
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_filter] at ht
    rcases ht with (rfl|⟨htS,_⟩)|ht1
    · exact hyS
    · exact htS
    · exact hT1sub ht1
   have hsplit2:(S \ T2).card+T2.card=S.card :=
    Finset.card_sdiff_add_card_eq_card hT2sub
   have hS2:1<=(S \ T2).card:=by omega
   obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0<(S \ T2).card)
   have hzS:z∈S:=(Finset.mem_sdiff.mp hz).1
   have hzx:z≠x:=by
    intro h
    exact (Finset.mem_sdiff.mp hz).2 (h▸Finset.mem_union_right _ (Finset.mem_insert_self x _))
   have hzy:z≠y:=by
    intro h
    exact (Finset.mem_sdiff.mp hz).2
     (h▸Finset.mem_union_left _ (Finset.mem_insert_self y _))
   have hnxz:¬ G.Adj x z:=by
    intro h
    exact (Finset.mem_sdiff.mp hz).2
     (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS,h⟩)))
   have hnyz:¬ G.Adj y z:=by
    intro h
    exact (Finset.mem_sdiff.mp hz).2
     (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS,h⟩)))
   exact False.elim (claw_false hclaw (hvS hx) (hvS hyS) (hvS hzS) hyx.symm hzx.symm hzy.symm
    hnxy hnxz hnyz)
private lemma nbhd_matching {V:Type} {G:SimpleGraph V}
  [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hclaw:∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c ->
   a≠b->a≠c->b≠c->G.Adj a b\/G.Adj a c\/G.Adj b c)
  (hno4:¬ ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4)
  {v:V} (hdeg:G.degree v=4) :
  ∃ w u x y:V,G.Adj v w/\G.Adj v u/\G.Adj v x/\G.Adj v y /\
   G.Adj w u/\G.Adj x y/\w≠u/\x≠y/\w≠x/\w≠y/\u≠x/\u≠y /\
   ¬ G.Adj w x/\¬ G.Adj w y/\¬ G.Adj u x/\¬ G.Adj u y:=by
 let S:=nbh G v
 have hcard:S.card=4:=by simp [S,SimpleGraph.card_neighborFinset_eq_degree,hdeg]
 have hvS:∀ {t},t∈S->G.Adj v t:=fun {t} ht=>(mNb G v t).mp ht
 have hatMost:∀ a∈S,∀ b∈S,∀ c∈S,G.Adj a b->G.Adj a c->b=c:=by
  intro a ha b hb c hc hab hac
  by_contra hbc
  exact hno4 (e4 (hvS hb) hab.symm hac (hvS hc).symm
   (hvS ha).ne hbc)
 have hone:∀ a∈S,∃ b∈S,G.Adj a b:=by
  intro a ha
  by_contra hnone
  have h3:(S.erase a).card=3:=by
   have:=Finset.card_erase_add_one ha
   omega
  obtain ⟨b,hb⟩:=Finset.card_pos.mp (by omega:0<(S.erase a).card)
  have hlt:1<(S.erase a).card:=by omega
  obtain ⟨c,hc,hcb⟩:=Finset.exists_mem_ne hlt b
  have hc_eb:c∈(S.erase a).erase b:=Finset.mem_erase.mpr ⟨hcb,hc⟩
  have h2:((S.erase a).erase b).card=2:=by
   rw [Finset.card_erase_of_mem hb]
   omega
  have h1:(((S.erase a).erase b).erase c).card=1:=by
   rw [Finset.card_erase_of_mem hc_eb]
   omega
  obtain ⟨d,hd⟩:=Finset.card_pos.mp (by omega:0<(((S.erase a).erase b).erase c).card)
  have hdc:d≠c:=(Finset.mem_erase.mp hd).1
  have hd1:d∈(S.erase a).erase b:=(Finset.mem_erase.mp hd).2
  have hdb:d≠b:=(Finset.mem_erase.mp hd1).1
  have hd2:d∈S.erase a:=(Finset.mem_erase.mp hd1).2
  have hda:d≠a:=(Finset.mem_erase.mp hd2).1
  have hdS:d∈S:=(Finset.mem_erase.mp hd2).2
  have hbS:b∈S:=(Finset.mem_erase.mp hb).2
  have hcS:c∈S:=(Finset.mem_erase.mp hc).2
  have hba:b≠a:=(Finset.mem_erase.mp hb).1
  have hca:c≠a:=(Finset.mem_erase.mp hc).1
  have hnab:¬ G.Adj a b:=by
   intro h
   exact hnone ⟨b,hbS,h⟩
  have hnac:¬ G.Adj a c:=by
   intro h
   exact hnone ⟨c,hcS,h⟩
  have hnad:¬ G.Adj a d:=by
   intro h
   exact hnone ⟨d,hdS,h⟩
  by_cases hbc:G.Adj b c
  · by_cases hbd:G.Adj b d
    · exact hdc (hatMost b hbS d hdS c hcS hbd hbc)
    · by_cases hcd:G.Adj c d
      · exact hdb (hatMost c hcS d hdS b hbS hcd hbc.symm)
      · exact claw_false hclaw (hvS ha) (hvS hbS) (hvS hdS) hba.symm hda.symm hdb.symm
         hnab hnad hbd
  · exact claw_false hclaw (hvS ha) (hvS hbS) (hvS hcS) hba.symm hca.symm hcb.symm
     hnab hnac hbc
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (by omega:0<S.card)
 obtain ⟨u,hu,hwu⟩:=hone w hw
 have hpair_sub:({w,u}:Finset V)⊆S:=by
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact hw
  · exact hu
 have hpair_card:({w,u}:Finset V).card=2:=Finset.card_pair hwu.ne
 have hsplit:(S \ {w,u}).card+({w,u}:Finset V).card=S.card :=
  Finset.card_sdiff_add_card_eq_card hpair_sub
 have hrest:(S \ {w,u}).card=2:=by simp [hpair_card,hcard] at hsplit; omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<(S \ {w,u}).card)
 have hxS:x∈S:=(Finset.mem_sdiff.mp hx).1
 obtain ⟨y,hyS,hxy⟩:=hone x hxS
 have hx_ne_w:x≠w:=by
  intro h
  exact (Finset.mem_sdiff.mp hx).2 (by simp [h])
 have hx_ne_u:x≠u:=by
  intro h
  exact (Finset.mem_sdiff.mp hx).2 (by simp [h])
 have hy_ne_w:y≠w:=by
  intro h
  exact hx_ne_u (hatMost w hw x hxS u hu (h▸hxy).symm hwu)
 have hy_ne_u:y≠u:=by
  intro h
  exact hx_ne_w (hatMost u hu x hxS w hw (h▸hxy).symm hwu.symm)
 have hwx:¬ G.Adj w x:=by
  intro h
  exact hx_ne_u (hatMost w hw x hxS u hu h hwu)
 have hwy:¬ G.Adj w y:=by
  intro h
  exact hy_ne_u (hatMost w hw y hyS u hu h hwu)
 have hux:¬ G.Adj u x:=by
  intro h
  exact hx_ne_w (hatMost u hu x hxS w hw h hwu.symm)
 have huy:¬ G.Adj u y:=by
  intro h
  exact hy_ne_w (hatMost u hu y hyS w hw h hwu.symm)
 exact ⟨w,u,x,y,hvS hw,hvS hu,hvS hxS,hvS hyS,hwu,hxy,hwu.ne,hxy.ne,
  hx_ne_w.symm,hy_ne_w.symm,hx_ne_u.symm,hy_ne_u.symm,hwx,hwy,hux,huy⟩
private lemma exists_common_neighbor
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hclaw:∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c ->
   a≠b->a≠c->b≠c->G.Adj a b\/G.Adj a c\/G.Adj b c)
  (hno4:¬ ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4)
  {u v:V} (huv:G.Adj u v) (hdeg:G.degree u=4) :
  ∃ z:V,G.Adj u z/\G.Adj v z:=by
 obtain ⟨w,uu,x,y,huw,huu,hux,huy,hwu,hxy,hwuu,hxyne,hwx,hwy,huux,huuy,
   _,_,_,_⟩:=nbhd_matching hclaw hno4 hdeg
 let N4:Finset V:=insert w (insert uu (insert x {y}))
 have hcard4:N4.card=4:=by
  have hw_out:w∉insert uu (insert x ({y}:Finset V)):=by
   simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
   exact ⟨hwuu,hwx,hwy⟩
  have huu_out:uu∉insert x ({y}:Finset V):=by
   simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
   exact ⟨huux,huuy⟩
  have hx_out:x∉({y}:Finset V):=by
   simp only [Finset.mem_singleton]
   exact hxyne
  rw [Finset.card_insert_of_notMem hw_out,Finset.card_insert_of_notMem huu_out,
   Finset.card_insert_of_notMem hx_out,Finset.card_singleton]
 have hsub:N4⊆nbh G u:=by
  intro z hz
  dsimp [N4] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with hz|hz|hz|hz
  · rw [hz]; exact (mNb G u w).mpr huw
  · rw [hz]; exact (mNb G u uu).mpr huu
  · rw [hz]; exact (mNb G u x).mpr hux
  · rw [hz]; exact (mNb G u y).mpr huy
 have hNcard:(nbh G u).card=4:=by simp [SimpleGraph.card_neighborFinset_eq_degree,hdeg]
 have hN:N4=nbh G u :=
  Finset.eq_of_subset_of_card_le hsub (by simp [hcard4,hNcard])
 have hvN:v∈N4:=by
  rw [hN]
  exact (mNb G u v).mpr huv
 dsimp [N4] at hvN
 simp only [Finset.mem_insert,Finset.mem_singleton] at hvN
 rcases hvN with hv|hv|hv|hv
 · subst hv
   exact ⟨uu,huu,hwu⟩
 · subst hv
   exact ⟨w,huw,hwu.symm⟩
 · subst hv
   exact ⟨y,huy,hxy⟩
 · subst hv
   exact ⟨x,hux,hxy.symm⟩
private lemma common_neighbor_eq
  {V:Type} {G:SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  (hno4:¬ ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4)
  {u v z1 z2:V} (huv:G.Adj u v)
  (h1u:G.Adj u z1) (h1v:G.Adj v z1) (h2u:G.Adj u z2) (h2v:G.Adj v z2) :
  z1=z2:=by
 by_contra hne
 exact hno4 (e4 h1u.symm h2u h2v.symm h1v hne huv.ne)
private lemma exists_detour_list {V:Type} {G:SimpleGraph V}
  (vert apex:ℕ->V) (m E:ℕ) (hm:m<=E)
  (hedge:∀ e,e < E->G.Adj (vert e) (vert (e+1)))
  (hapex1:∀ e,e < m->G.Adj (vert e) (apex e))
  (hapex2:∀ e,e < m->G.Adj (apex e) (vert (e+1)))
  (hvert_inj:∀ i j,i<=E->j<=E->vert i=vert j->i=j)
  (hapex_inj:∀ i j,i < m->j < m->apex i=apex j->i=j)
  (hapex_fresh:∀ i j,i < m->j<=E->apex i≠vert j) :
  ∃ lst:List V,∃ (hne:lst≠[]),
   lst.head hne=vert 0/\lst.getLast hne=vert E/\lst.IsChain G.Adj/\lst.Nodup /\
    lst.length=E+m+1 /\
    ∀ z∈lst,(∃ i,i<=E/\z=vert i)\/(∃ i,i < m/\z=apex i):=by
 suffices ∀ n m',n<=E->m'<=m->m'<=n ->
   ∃ lst:List V,∃ (hne:lst≠[]),
    lst.head hne=vert 0/\lst.getLast hne=vert n/\lst.IsChain G.Adj/\lst.Nodup /\
     lst.length=n+m'+1 /\
     ∀ z∈lst,(∃ i,i<=n/\z=vert i)\/(∃ i,i< m'/\z=apex i) by
  exact this E m le_rfl le_rfl hm
 intro n m' hn hm' hmn
 induction n generalizing m' with
|zero =>
  have hm0:m'=0:=by omega
  subst hm0
  refine ⟨[vert 0],by simp,by simp,by simp,List.isChain_singleton _,?_,by simp,?_⟩
  · simp
  · intro z hz
    simp only [List.mem_singleton] at hz
    exact Or.inl ⟨0,le_rfl,hz⟩
|succ n ih =>
  have hmin:min m' n<=n:=Nat.min_le_right _ _
  obtain ⟨lst,hne,hhead,hlast,hchain,hnodup,hlen,hmem⟩ :=
   ih (min m' n) (by omega) (le_trans (Nat.min_le_left m' n) hm') (Nat.min_le_right m' n)
  by_cases hdet:n< m'
  · have hnm:n< m:=lt_of_lt_of_le hdet hm'
    have hnap:apex n≠vert (n+1):=hapex_fresh n (n+1) hnm (by omega)
    have hadd:([apex n,vert (n+1)]:List V).Nodup:=by simp [hnap]
    let lst':=lst ++ [apex n,vert (n+1)]
    have hne':lst'≠[]:=by simp [lst']
    have hfreshA:apex n∉lst:=by
     intro hz
     rcases hmem _ hz with ⟨i,hi,hzi⟩|⟨i,hi,hzi⟩
     · exact hapex_fresh n i hnm (le_trans hi (by omega)) hzi
     · have hi_lt:i<n:=lt_of_lt_of_le hi (Nat.min_le_right m' n)
       have hi_m:i< m :=
        lt_of_lt_of_le hi (le_trans (Nat.min_le_left m' n) hm')
       exact (ne_of_lt hi_lt) (hapex_inj i n hi_m hnm hzi.symm)
    have hfreshV:vert (n+1)∉lst ++ [apex n]:=by
     intro hz
     simp only [List.mem_append,List.mem_singleton] at hz
     rcases hz with hz|hz
     · rcases hmem _ hz with ⟨i,hi,hzi⟩|⟨i,hi,hzi⟩
       · have heqi:=hvert_inj i (n+1) (le_trans hi (by omega)) (by omega) hzi.symm
         omega
       · exact hapex_fresh i (n+1)
          (lt_of_lt_of_le hi (le_trans (Nat.min_le_left m' n) hm')) (by omega) hzi.symm
     · exact hnap hz.symm
    refine ⟨lst',hne',?_,?_,?_,?_,?_,?_⟩
    · simpa [lst',List.head_append_of_ne_nil hne] using hhead
    · simp [lst',hlast]
    · refine hchain.append ?_ ?_
      · rw [List.isChain_cons_cons]
        exact ⟨hapex2 n hnm,List.isChain_singleton _⟩
      · intro a ha b hb
        have ha':vert n=a:=by simpa [List.getLast?_eq_some_getLast hne,hlast] using ha
        have hb':apex n=b:=by simpa [List.head?_cons] using hb
        rw [<- ha',<- hb']
        exact hapex1 n hnm
    · refine hnodup.append hadd ?_
      intro z hz1 hz2
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz2
      rcases hz2 with hz2|hz2
      · exact hfreshA (hz2▸hz1)
      · exact hfreshV (List.mem_append_left _ (hz2▸hz1))
    · dsimp [lst']
      rw [List.length_append,hlen]
      have hminn:min m' n=n:=by omega
      have hm':m'=n+1:=by omega
      simp [hminn,hm',List.length_cons,List.length_nil]
      omega
    · intro z hz
      dsimp [lst'] at hz
      simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,
       or_false] at hz
      rcases hz with hz|hz|hz
      · rcases hmem z hz with ⟨i,hi,hzi⟩|⟨i,hi,hzi⟩
        · exact Or.inl ⟨i,le_trans hi (by omega),hzi⟩
        · exact Or.inr ⟨i,lt_of_lt_of_le hi (Nat.min_le_left _ _),hzi⟩
      · exact Or.inr ⟨n,hdet,hz⟩
      · exact Or.inl ⟨n+1,le_rfl,hz⟩
  · have hndet:min m' n=m':=by omega
    have hfreshV:vert (n+1)∉lst:=by
     intro hz
     rcases hmem _ hz with ⟨i,hi,hzi⟩|⟨i,hi,hzi⟩
     · have heqi:=hvert_inj i (n+1) (le_trans hi (by omega)) (by omega) hzi.symm
       omega
     · exact hapex_fresh i (n+1)
        (lt_of_lt_of_le hi (le_trans (Nat.min_le_left m' n) hm')) (by omega) hzi.symm
    let lst':=lst ++ [vert (n+1)]
    have hne':lst'≠[]:=by simp [lst']
    refine ⟨lst',hne',?_,?_,?_,?_,?_,?_⟩
    · simpa [lst',List.head_append_of_ne_nil hne] using hhead
    · simp [lst']
    · refine hchain.append (List.isChain_singleton _) ?_
      intro a ha b hb
      have ha':vert n=a:=by simpa [List.getLast?_eq_some_getLast hne,hlast] using ha
      have hb':vert (n+1)=b:=by simpa [List.head?_singleton] using hb
      rw [<- ha',<- hb']
      exact hedge n (by omega)
    · refine hnodup.append (by simp) ?_
      intro z hz1 hz2
      simp only [List.mem_singleton] at hz2
      exact hfreshV (hz2▸hz1)
    · dsimp [lst']
      rw [List.length_append,hlen,hndet]
      simp [List.length_singleton]
      omega
    · intro z hz
      dsimp [lst'] at hz
      simp only [List.mem_append,List.mem_singleton] at hz
      rcases hz with hz|rfl
      · rcases hmem z hz with ⟨i,hi,hzi⟩|⟨i,hi,hzi⟩
        · exact Or.inl ⟨i,le_trans hi (by omega),hzi⟩
        · exact Or.inr ⟨i,lt_of_lt_of_le hi (by rw [hndet]),hzi⟩
      · exact Or.inl ⟨n+1,le_rfl,rfl⟩
private lemma walk_between_indices {V:Type} {G:SimpleGraph V} {s t:V}
  (p:G.Walk s t) {i j:ℕ} (hij:i<=j) (hj:j<=p.length) :
  ∃ q:G.Walk (p.getVert i) (p.getVert j),q.length=j-i /\
   ∀ {n:ℕ},n<=q.length->q.getVert n=p.getVert (i+n):=by
 let raw:=(p.drop i).take (j-i)
 have hend:(p.drop i).getVert (j-i)=p.getVert j:=by
  rw [Walk.drop_getVert]
  congr 1
  omega
 let q:=raw.copy rfl hend
 refine ⟨q,?_,?_⟩
 · rw [Walk.length_copy,Walk.take_length,Walk.drop_length]
   have hmin:j-i<=p.length-i:=Nat.sub_le_sub_right hj i
   rw [Nat.min_eq_left hmin]
 · intro n hn
   rw [Walk.getVert_copy,Walk.take_getVert,Walk.drop_getVert]
   have hn':n<=j-i:=by
    rw [Walk.length_copy,Walk.take_length,Walk.drop_length] at hn
    omega
   rw [Nat.min_eq_right hn']
theorem claw4
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hmin:4<=G.minDegree)
  (hclaw:∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c ->
   a≠b->a≠c->b≠c->G.Adj a b\/G.Adj a c\/G.Adj b c) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 classical
 have hne:Nonempty V:=by
  by_contra hempty
  have:IsEmpty V:=not_nonempty_iff.mp hempty
  have:Subsingleton V:=⟨fun u=>isEmptyElim u⟩
  have:G.minDegree=0:=G.minDegree_of_subsingleton
  omega
 have hdeg:∀ v:V,4<=G.degree v:=fun v=>le_trans hmin (G.minDegree_le_degree v)
 by_cases hbig:∃ v:V,5<=G.degree v
 · obtain ⟨v,hv⟩:=hbig
   obtain ⟨w,c,hc,hlen⟩:=c4_of_claw_free_degree_ge_five hclaw hv
   exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
 · have h4:∀ v:V,G.degree v=4:=by
    intro v
    have hge:4<=G.degree v:=hdeg v
    have hlt:G.degree v<=4:=by
     by_contra hgt
     exact hbig ⟨v,by omega⟩
    omega
   by_cases hc4:∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4
   · obtain ⟨w,c,hc,hlen⟩:=hc4
     exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
   · have hno4:¬ ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4:=hc4
     obtain ⟨s,t,p,hp,hmax⟩ :=
      Walk.exists_isPath_forall_isPath_length_le_length G
     have hmem:∀ {z:V},G.Adj t z->z∈p.support:=by
      intro z hz
      by_contra hnot
      have hsup:(p.concat hz).support.Nodup:=by
       rw [Walk.support_concat]
       exact hp.support_nodup.append (List.nodup_singleton z) (by
        intro w hw hzw
        simp only [List.mem_singleton] at hzw
        exact hnot (hzw▸hw))
      have hpath:(p.concat hz).IsPath:=Walk.IsPath.mk' hsup
      have hle:=hmax s z (p.concat hz) hpath
      have hlt:p.length<(p.concat hz).length:=by
       rw [Walk.length_concat]
       omega
      omega
     obtain ⟨a,ap,b,bp,hta,htap,htb,htbp,haap,hbbp,ha_ap,hb_bp,ha_b,ha_bp,
       hap_b,hap_bp,hnab,hnabp,hnapb,hnapbp⟩ :=
      nbhd_matching hclaw hno4 (h4 t)
     have ha_mem:a∈p.support:=hmem hta
     have hap_mem:ap∈p.support:=hmem htap
     have hb_mem:b∈p.support:=hmem htb
     have hbp_mem:bp∈p.support:=hmem htbp
     let N4:Finset V:=insert a (insert ap (insert b {bp}))
     have hcard4:N4.card=4:=by
      have ha_out:a∉insert ap (insert b ({bp}:Finset V)):=by
       simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
       exact ⟨ha_ap,ha_b,ha_bp⟩
      have hap_out:ap∉insert b ({bp}:Finset V):=by
       simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
       exact ⟨hap_b,hap_bp⟩
      have hb_out:b∉({bp}:Finset V):=by
       simp only [Finset.mem_singleton]
       exact hb_bp
      rw [Finset.card_insert_of_notMem ha_out,Finset.card_insert_of_notMem hap_out,
       Finset.card_insert_of_notMem hb_out,Finset.card_singleton]
     have hNsub:N4⊆nbh G t:=by
      intro z hz
      dsimp [N4] at hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with hza|hzap|hzb|hzbp
      · rw [hza]
        exact (mNb G t a).mpr hta
      · rw [hzap]
        exact (mNb G t ap).mpr htap
      · rw [hzb]
        exact (mNb G t b).mpr htb
      · rw [hzbp]
        exact (mNb G t bp).mpr htbp
     have hNcard:(nbh G t).card=4:=by simp [SimpleGraph.card_neighborFinset_eq_degree,h4 t]
     have hN:N4=nbh G t :=
      Finset.eq_of_subset_of_card_le hNsub (by simp [hcard4,hNcard])
     have honly:∀ {z:V},G.Adj t z->z=a\/z=ap\/z=b\/z=bp:=by
      intro z hz
      have hzN:z∈N4:=by
       rw [hN]
       exact (mNb G t z).mpr hz
      dsimp [N4] at hzN
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hzN
     let lengths:Set ℕ :=
      {n|∃ x y:V,
       (((x=a\/x=ap)/\(y=b\/y=bp)) \/
        ((x=b\/x=bp)/\(y=a\/y=ap))) /\
       ∃ q:G.Walk x y,q.length=n/\t∉q.support}
     have hlengths:lengths.Nonempty:=by
      have hia_get:=p.getVert_support_idxOf ha_mem
      have hib_get:=p.getVert_support_idxOf hb_mem
      have hia_lt:p.support.idxOf a<p.length:=by
       have hlt:=List.idxOf_lt_length_of_mem ha_mem
       rw [p.length_support] at hlt
       by_contra hge
       have hia_eq:p.support.idxOf a=p.length:=by omega
       have:a=t:=by rw [<- hia_get,hia_eq,p.getVert_length]
       exact hta.ne this.symm
      have hib_lt:p.support.idxOf b<p.length:=by
       have hlt:=List.idxOf_lt_length_of_mem hb_mem
       rw [p.length_support] at hlt
       by_contra hge
       have hib_eq:p.support.idxOf b=p.length:=by omega
       have:b=t:=by rw [<- hib_get,hib_eq,p.getVert_length]
       exact htb.ne this.symm
      have hia_le:p.support.idxOf a<=p.length:=le_of_lt hia_lt
      have hib_le:p.support.idxOf b<=p.length:=le_of_lt hib_lt
      by_cases hord:p.support.idxOf a<=p.support.idxOf b
      · obtain ⟨q,hqlen,hqget⟩:=walk_between_indices p hord hib_le
        have htq:t∉q.support:=by
         intro ht
         obtain ⟨n,hn,hnle⟩:=(Walk.mem_support_iff_exists_getVert).mp ht
         have hpn:p.getVert (p.support.idxOf a+n)=t:=by rw [<- hqget hnle,hn]
         have hbound:p.support.idxOf a+n<=p.support.idxOf b:=by
          have:n<=p.support.idxOf b-p.support.idxOf a:=by rwa [hqlen] at hnle
          omega
         have hple:p.support.idxOf a+n<=p.length:=le_trans hbound hib_le
         have hend:=(hp.getVert_eq_end_iff hple).mp hpn
         omega
        let q':=q.copy hia_get hib_get
        refine ⟨q'.length,a,b,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩,q',rfl,?_⟩
        rw [Walk.support_copy]
        exact htq
      · have hord':p.support.idxOf b<=p.support.idxOf a:=by omega
        obtain ⟨q,hqlen,hqget⟩:=walk_between_indices p hord' hia_le
        have htq:t∉q.support:=by
         intro ht
         obtain ⟨n,hn,hnle⟩:=(Walk.mem_support_iff_exists_getVert).mp ht
         have hpn:p.getVert (p.support.idxOf b+n)=t:=by rw [<- hqget hnle,hn]
         have hbound:p.support.idxOf b+n<=p.support.idxOf a:=by
          have:n<=p.support.idxOf a-p.support.idxOf b:=by rwa [hqlen] at hnle
          omega
         have hple:p.support.idxOf b+n<=p.length:=le_trans hbound hia_le
         have hend:=(hp.getVert_eq_end_iff hple).mp hpn
         omega
        let q':=q.copy hib_get hia_get
        refine ⟨q'.length,b,a,Or.inr ⟨Or.inl rfl,Or.inl rfl⟩,q',rfl,?_⟩
        rw [Walk.support_copy]
        exact htq
     have hmin:=Nat.sInf_mem hlengths
     obtain ⟨x,y,hcross,q,hqlen,hqavoid⟩:=hmin
     have hxt:G.Adj t x:=by
      rcases hcross with ⟨hx,_⟩|⟨hx,_⟩
      · rcases hx with rfl|rfl
        · exact hta
        · exact htap
      · rcases hx with rfl|rfl
        · exact htb
        · exact htbp
     have hyt:G.Adj t y:=by
      rcases hcross with ⟨_,hy⟩|⟨_,hy⟩
      · rcases hy with rfl|rfl
        · exact htb
        · exact htbp
      · rcases hy with rfl|rfl
        · exact hta
        · exact htap
     have hnadj:¬ G.Adj x y:=by
      rcases hcross with ⟨hx,hy⟩|⟨hx,hy⟩
      · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact hnab
        · exact hnabp
        · exact hnapb
        · exact hnapbp
      · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact fun h=>hnab h.symm
        · exact fun h=>hnapb h.symm
        · exact fun h=>hnabp h.symm
        · exact fun h=>hnapbp h.symm
     have hxy_ne:x≠y:=by
      intro h
      rcases hcross with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
       rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact ha_b h
      · exact ha_bp h
      · exact hap_b h
      · exact hap_bp h
      · exact ha_b h.symm
      · exact hap_b h.symm
      · exact ha_bp h.symm
      · exact hap_bp h.symm
     have hpath:q.IsPath:=by
      rw [Walk.isPath_def]
      by_contra hnd
      rw [List.nodup_iff_injective_get] at hnd
      obtain ⟨i,j,heq,hine⟩:=Function.not_injective_iff.mp hnd
      have hij:i.1≠j.1:=by
       intro h
       exact hine (Fin.ext h)
      have hvi:q.getVert i.1=q.support.get i:=by
       rw [<- Walk.support_getElem_eq_getVert]
       rfl
      have hvj:q.getVert j.1=q.support.get j:=by
       rw [<- Walk.support_getElem_eq_getVert]
       rfl
      have heqv:q.getVert i.1=q.getVert j.1:=by rw [hvi,hvj,heq]
      have hi_le:i.1<=q.length:=by
       have hlt:i.1<q.support.length:=i.isLt
       have hlen:q.support.length=q.length+1:=q.length_support
       omega
      have hj_le:j.1<=q.length:=by
       have hlt:j.1<q.support.length:=j.isLt
       have hlen:q.support.length=q.length+1:=q.length_support
       omega
      rcases Nat.lt_or_gt_of_ne hij with hlt|hlt
      · let left:=q.take i.1
        let right:=(q.drop j.1).copy heqv.symm rfl
        let q':=left.append right
        have hlen':q'.length=i.1+(q.length-j.1):=by
         rw [Walk.length_append,Walk.length_copy,Walk.take_length,Walk.drop_length]
         omega
        have hlt':q'.length<q.length:=by omega
        have hav:t∉q'.support:=by
         intro ht
         rw [Walk.support_append,Walk.support_copy,Walk.support_take,
          Walk.drop_support_eq_support_drop_min] at ht
         simp only [List.mem_append] at ht
         rcases ht with ht|ht
         · exact hqavoid (List.mem_of_mem_take ht)
         · exact hqavoid (List.mem_of_mem_drop (List.mem_of_mem_tail ht))
        have hmem':q'.length∈lengths:=⟨x,y,hcross,q',rfl,hav⟩
        have hle:=Nat.sInf_le hmem'
        rw [<- hqlen] at hle
        omega
      · let left:=q.take j.1
        let right:=(q.drop i.1).copy heqv rfl
        let q':=left.append right
        have hlen':q'.length=j.1+(q.length-i.1):=by
         rw [Walk.length_append,Walk.length_copy,Walk.take_length,Walk.drop_length]
         omega
        have hlt':q'.length<q.length:=by omega
        have hav:t∉q'.support:=by
         intro ht
         rw [Walk.support_append,Walk.support_copy,Walk.support_take,
          Walk.drop_support_eq_support_drop_min] at ht
         simp only [List.mem_append] at ht
         rcases ht with ht|ht
         · exact hqavoid (List.mem_of_mem_take ht)
         · exact hqavoid (List.mem_of_mem_drop (List.mem_of_mem_tail ht))
        have hmem':q'.length∈lengths:=⟨x,y,hcross,q',rfl,hav⟩
        have hle:=Nat.sInf_le hmem'
        rw [<- hqlen] at hle
        omega
     have hL3:3<=q.length:=by
      have h0:q.length≠0:=by
       intro h0
       cases q with
      |nil=>exact hxy_ne rfl
      |cons=>simp [Walk.length_cons] at h0
      have h1:q.length≠1:=by
       intro h1
       have hadj:=q.adj_getVert_succ (by omega:0<q.length)
       have h0v:q.getVert 0=x:=q.getVert_zero
       have h1v:q.getVert 1=y:=by simpa [h1] using q.getVert_length
       exact hnadj (by simpa [h0v,h1v] using hadj)
      have h2:q.length≠2:=by
       intro h2
       have hadj0:=q.adj_getVert_succ (by omega:0<q.length)
       have hadj1:=q.adj_getVert_succ (by omega:1<q.length)
       have h0v:q.getVert 0=x:=q.getVert_zero
       have h2v:q.getVert 2=y:=by simpa [h2] using q.getVert_length
       have h12:G.Adj (q.getVert 1) y:=by simpa [h2v] using hadj1
       have h01:G.Adj x (q.getVert 1):=by simpa [h0v] using hadj0
       have htm:t≠q.getVert 1:=by
        intro htm
        exact hqavoid (htm▸q.getVert_mem_support 1)
       exact hno4 (e4 hxt h01 h12 hyt.symm htm hxy_ne)
      omega
     have hmate_start:∃ m:V,G.Adj x m/\G.Adj t m/\m≠y/\m≠x /\
       (((m=a\/m=ap)/\(y=b\/y=bp)) \/
        ((m=b\/m=bp)/\(y=a\/y=ap))):=by
      rcases hcross with ⟨hx,hy⟩|⟨hx,hy⟩
      · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact ⟨ap,haap,htap,hap_b,ha_ap.symm,Or.inl ⟨Or.inr rfl,Or.inl rfl⟩⟩
        · exact ⟨ap,haap,htap,hap_bp,ha_ap.symm,Or.inl ⟨Or.inr rfl,Or.inr rfl⟩⟩
        · exact ⟨a,haap.symm,hta,ha_b,ha_ap,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
        · exact ⟨a,haap.symm,hta,ha_bp,ha_ap,Or.inl ⟨Or.inl rfl,Or.inr rfl⟩⟩
      · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact ⟨bp,hbbp,htbp,ha_bp.symm,hb_bp.symm,Or.inr ⟨Or.inr rfl,Or.inl rfl⟩⟩
        · exact ⟨bp,hbbp,htbp,hap_bp.symm,hb_bp.symm,Or.inr ⟨Or.inr rfl,Or.inr rfl⟩⟩
        · exact ⟨b,hbbp.symm,htb,ha_b.symm,hb_bp,Or.inr ⟨Or.inl rfl,Or.inl rfl⟩⟩
        · exact ⟨b,hbbp.symm,htb,hap_b.symm,hb_bp,Or.inr ⟨Or.inl rfl,Or.inr rfl⟩⟩
     have hmate_end:∃ m:V,G.Adj y m/\G.Adj t m/\m≠x/\m≠y /\
       (((x=a\/x=ap)/\(m=b\/m=bp)) \/
        ((x=b\/x=bp)/\(m=a\/m=ap))):=by
      rcases hcross with ⟨hx,hy⟩|⟨hx,hy⟩
      · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact ⟨bp,hbbp,htbp,ha_bp.symm,hb_bp.symm,Or.inl ⟨Or.inl rfl,Or.inr rfl⟩⟩
        · exact ⟨b,hbbp.symm,htb,ha_b.symm,hb_bp,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
        · exact ⟨bp,hbbp,htbp,hap_bp.symm,hb_bp.symm,Or.inl ⟨Or.inr rfl,Or.inr rfl⟩⟩
        · exact ⟨b,hbbp.symm,htb,hap_b.symm,hb_bp,Or.inl ⟨Or.inr rfl,Or.inl rfl⟩⟩
      · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact ⟨ap,haap,htap,hap_b,ha_ap.symm,Or.inr ⟨Or.inl rfl,Or.inr rfl⟩⟩
        · exact ⟨a,haap.symm,hta,ha_b,ha_ap,Or.inr ⟨Or.inl rfl,Or.inl rfl⟩⟩
        · exact ⟨ap,haap,htap,hap_bp,ha_ap.symm,Or.inr ⟨Or.inr rfl,Or.inr rfl⟩⟩
        · exact ⟨a,haap.symm,hta,ha_bp,ha_ap,Or.inr ⟨Or.inr rfl,Or.inl rfl⟩⟩
     obtain ⟨mx,hxmx,htmx,hmxy,hmmx,hcrossx⟩:=hmate_start
     obtain ⟨my,hymy,htmy,hmyx,hmmy,hcrossy⟩:=hmate_end
     have hmx_out:mx∉q.support:=by
      intro hmx
      obtain ⟨n,hn,hnle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmx
      have hn0:n≠0:=by
       intro h
       exact hmmx (by rw [<- hn,h,q.getVert_zero])
      have hnL:n≠q.length:=by
       intro h
       exact hmxy (by rw [<- hn,h,q.getVert_length])
      have hnpos:0<n:=by omega
      have hnlt:n<q.length:=by omega
      let q2:=(q.drop n).copy hn rfl
      have hlen2:q2.length=q.length-n:=by rw [Walk.length_copy,Walk.drop_length]
      have hlt2:q2.length<q.length:=by omega
      have hav:t∉q2.support:=by
       intro ht
       rw [Walk.support_copy,Walk.drop_support_eq_support_drop_min] at ht
       exact hqavoid (List.mem_of_mem_drop ht)
      have hmem2:q2.length∈lengths:=⟨mx,y,hcrossx,q2,rfl,hav⟩
      have hle:=Nat.sInf_le hmem2
      rw [<- hqlen] at hle
      omega
     have hmy_out:my∉q.support:=by
      intro hmy
      obtain ⟨n,hn,hnle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmy
      have hn0:n≠0:=by
       intro h
       exact hmyx (by rw [<- hn,h,q.getVert_zero])
      have hnL:n≠q.length:=by
       intro h
       exact hmmy (by rw [<- hn,h,q.getVert_length])
      have hnpos:0<n:=by omega
      have hnlt:n<q.length:=by omega
      let q2:=(q.take n).copy rfl hn
      have hlen2:q2.length=n:=by
       rw [Walk.length_copy,Walk.take_length]
       omega
      have hlt2:q2.length<q.length:=by omega
      have hav:t∉q2.support:=by
       intro ht
       rw [Walk.support_copy,Walk.support_take] at ht
       exact hqavoid (List.mem_of_mem_take ht)
      have hmem2:q2.length∈lengths:=⟨x,my,hcrossy,q2,rfl,hav⟩
      have hle:=Nat.sInf_le hmem2
      rw [<- hqlen] at hle
      omega
     have hmxmy:mx≠my:=by
      intro hmxmy
      rcases hcross with ⟨hx,hy⟩|⟨hx,hy⟩
      · have hmxL:mx=a\/mx=ap:=by
         rcases hcrossx with ⟨hm,_⟩|⟨_,hy'⟩
         · exact hm
         · exact False.elim (by
            rcases hy with h1|h1 <;> rcases hy' with h2|h2
            · exact ha_b (h2.symm.trans h1)
            · exact hap_b (h2.symm.trans h1)
            · exact ha_bp (h2.symm.trans h1)
            · exact hap_bp (h2.symm.trans h1))
        have hmyR:my=b\/my=bp:=by
         rcases hcrossy with ⟨_,hm⟩|⟨hx',_⟩
         · exact hm
         · exact False.elim (by
            rcases hx with h1|h1 <;> rcases hx' with h2|h2
            · exact ha_b (h1.symm.trans h2)
            · exact ha_bp (h1.symm.trans h2)
            · exact hap_b (h1.symm.trans h2)
            · exact hap_bp (h1.symm.trans h2))
        rcases hmxL with rfl|rfl <;> rcases hmyR with rfl|rfl
        · exact ha_b hmxmy
        · exact ha_bp hmxmy
        · exact hap_b hmxmy
        · exact hap_bp hmxmy
      · have hmxR:mx=b\/mx=bp:=by
         rcases hcrossx with ⟨_,hy'⟩|⟨hm,_⟩
         · exact False.elim (by
            rcases hy with h1|h1 <;> rcases hy' with h2|h2
            · exact ha_b (h1.symm.trans h2)
            · exact ha_bp (h1.symm.trans h2)
            · exact hap_b (h1.symm.trans h2)
            · exact hap_bp (h1.symm.trans h2))
         · exact hm
        have hmyL:my=a\/my=ap:=by
         rcases hcrossy with ⟨hx',_⟩|⟨_,hm⟩
         · exact False.elim (by
            rcases hx with h1|h1 <;> rcases hx' with h2|h2
            · exact ha_b (h2.symm.trans h1)
            · exact hap_b (h2.symm.trans h1)
            · exact ha_bp (h2.symm.trans h1)
            · exact hap_bp (h2.symm.trans h1))
         · exact hm
        rcases hmxR with rfl|rfl <;> rcases hmyL with rfl|rfl
        · exact ha_b hmxmy.symm
        · exact hap_b hmxmy.symm
        · exact ha_bp hmxmy.symm
        · exact hap_bp hmxmy.symm
     let M4:Finset V:=insert x (insert mx (insert y {my}))
     have hMcard:M4.card=4:=by
      have hx_out:x∉insert mx (insert y ({my}:Finset V)):=by
       simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
       exact ⟨hmmx.symm,hxy_ne,hmyx.symm⟩
      have hmx_out:mx∉insert y ({my}:Finset V):=by
       simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
       exact ⟨hmxy,hmxmy⟩
      have hy_out:y∉({my}:Finset V):=by
       simp only [Finset.mem_singleton]
       exact hmmy.symm
      rw [Finset.card_insert_of_notMem hx_out,Finset.card_insert_of_notMem hmx_out,
       Finset.card_insert_of_notMem hy_out,Finset.card_singleton]
     have hxN:x∈N4:=by
      rw [hN]
      exact (mNb G t x).mpr hxt
     have hmxN:mx∈N4:=by
      rw [hN]
      exact (mNb G t mx).mpr htmx
     have hyN:y∈N4:=by
      rw [hN]
      exact (mNb G t y).mpr hyt
     have hmyN:my∈N4:=by
      rw [hN]
      exact (mNb G t my).mpr htmy
     have hMsub:M4⊆N4:=by
      intro z hz
      dsimp [M4] at hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with hz|hz|hz|hz
      · rw [hz]; exact hxN
      · rw [hz]; exact hmxN
      · rw [hz]; exact hyN
      · rw [hz]; exact hmyN
     have hMeq:M4=N4 :=
      Finset.eq_of_subset_of_card_le hMsub (by simp [hMcard,hcard4])
     have hinternal:∀ {n:ℕ},0 < n->n < q.length->¬ G.Adj t (q.getVert n):=by
      intro n hn0 hnlt hadj
      have hzM:q.getVert n∈M4:=by
       rw [hMeq,hN]
       exact (mNb G t (q.getVert n)).mpr hadj
      dsimp [M4] at hzM
      simp only [Finset.mem_insert,Finset.mem_singleton] at hzM
      have hmemn:q.getVert n∈q.support:=q.getVert_mem_support n
      rcases hzM with hz|hz|hz|hz
      · have:=(hpath.getVert_eq_start_iff (le_of_lt hnlt)).mp hz
        omega
      · exact hmx_out (hz▸hmemn)
      · have:=(hpath.getVert_eq_end_iff (le_of_lt hnlt)).mp hz
        omega
      · exact hmy_out (hz▸hmemn)
     have hginj:∀ {i j:ℕ},i<=q.length->j<=q.length ->
       q.getVert i=q.getVert j->i=j:=by
      intro i j hi hj heq
      have hnd:=hpath.support_nodup
      rw [List.nodup_iff_injective_get] at hnd
      have hlenS:=q.length_support
      have hi':i<q.support.length:=by omega
      have hj':j<q.support.length:=by omega
      have hgi:q.support.get ⟨i,hi'⟩=q.getVert i:=by simpa using (congrFun q.getVert_comp_val_eq_get_support ⟨i,hi'⟩).symm
      have hgj:q.support.get ⟨j,hj'⟩=q.getVert j:=by simpa using (congrFun q.getVert_comp_val_eq_get_support ⟨j,hj'⟩).symm
      have hgets:q.support.get ⟨i,hi'⟩=q.support.get ⟨j,hj'⟩:=by
       rw [hgi,hgj]
       exact heq
      exact congrArg Fin.val (hnd hgets)
     let E:=q.length+1
     let vert:ℕ->V:=fun i=>if i=0 then t else q.getVert (i-1)
     have hvert0:vert 0=t:=by simp [vert]
     have hvert_pos:∀ i,i≠0->vert i=q.getVert (i-1):=by
      intro i hi
      simp [vert,hi]
     have hvert_succ:∀ i,vert (i+1)=q.getVert i:=by
      intro i
      simp [vert]
     have hvert_y:vert E=y:=by simp [E,vert,q.getVert_length]
     have hvert_x:vert 1=x:=by simp [vert,q.getVert_zero]
     have hedge:∀ e,e < E->G.Adj (vert e) (vert (e+1)):=by
      intro e he
      by_cases he0:e=0
      · simpa [he0,hvert0,hvert_succ] using hxt
      · have hidx:e-1<q.length:=by dsimp [E] at he; omega
        have hadj:=q.adj_getVert_succ hidx
        have hstep:(e-1)+1=e:=by omega
        simpa [hvert_pos e he0,hvert_succ,hstep] using hadj
     have hcommon_all:∀ e,e < E ->
       ∃ z,G.Adj (vert e) z/\G.Adj (vert (e+1)) z:=by
      intro e he
      by_cases he0:e=0
      · refine ⟨mx,?_,?_⟩
        · simpa [he0,hvert0] using htmx
        · simpa [he0,hvert_x] using hxmx
      · exact exists_common_neighbor hclaw hno4 (hedge e he) (h4 (vert e))
     let apex:ℕ->V:=fun e =>
      if he:e<E then Classical.choose (hcommon_all e he) else t
     have hapex_adj:∀ e,(he:e < E) ->
       G.Adj (vert e) (apex e)/\G.Adj (vert (e+1)) (apex e):=by
      intro e he
      simpa [apex,he] using Classical.choose_spec (hcommon_all e he)
     have hapex0:apex 0=mx:=by
      have hadj:=hapex_adj 0 (by dsimp [E]; omega)
      exact (common_neighbor_eq hno4 hxt htmx hxmx
       (by simpa [hvert0] using hadj.1) (by simpa [hvert_x] using hadj.2)).symm
     have hfresh:∀ e j,e < E->j<=E->apex e≠vert j:=by
      intro e j he hj heq
      by_cases he0:e=0
      · have hmxj:mx=vert j:=by simpa [hapex0,he0] using heq
        by_cases hj0:j=0
        · exact htmx.ne (by simpa [hj0,hvert0] using hmxj.symm)
        · exact hmx_out (by
           rw [hmxj,hvert_pos j hj0]
           exact q.getVert_mem_support (j-1))
      · have hadj:=hapex_adj e he
        by_cases hj0:j=0
        · by_cases he1:e=1
          · have hright:G.Adj t (q.getVert 1):=by
             have h:=hadj.2.symm
             rw [heq,hj0,hvert0,he1] at h
             simpa [hvert_succ] using h
            exact hinternal (by omega:0<1) (by omega:1<q.length) hright
          · have hleft:G.Adj t (q.getVert (e-1)):=by
             have h:=hadj.1.symm
             rw [heq,hj0,hvert0] at h
             simpa [hvert_pos e he0] using h
            exact hinternal (by dsimp [E] at he; omega) (by dsimp [E] at he; omega) hleft
        · have hzL:G.Adj (q.getVert (e-1)) (q.getVert (j-1)):=by
           simpa [hvert_pos e he0,hvert_pos j hj0,heq] using hadj.1
          have hzR:G.Adj (q.getVert e) (q.getVert (j-1)):=by simpa [hvert_succ,hvert_pos j hj0,heq] using hadj.2
          have hk_ne:j-1≠e-1:=by
           intro hk
           exact G.irrefl (v:=q.getVert (e-1)) (by simpa [hk] using hzL)
          have hk_ne1:j-1≠e:=by
           intro hk
           exact G.irrefl (v:=q.getVert e) (by simpa [hk] using hzR)
          have hkL:j-1<=q.length:=by dsimp [E] at hj; omega
          rcases Nat.lt_or_gt_of_ne hk_ne with hlt|hgt
          · have hadjW:G.Adj (q.getVert (j-1)) (q.getVert e):=hzR.symm
            let w:=(q.take (j-1)).append (Walk.cons hadjW (q.drop e))
            have hltw:w.length<q.length:=by
             rw [Walk.length_append,Walk.length_cons,Walk.take_length,Walk.drop_length,
              Nat.min_eq_left hkL]
             dsimp [E] at he hj
             omega
            have hav:t∉w.support:=by
             intro ht
             rw [Walk.support_append,Walk.support_cons,Walk.support_take,
              Walk.drop_support_eq_support_drop_min] at ht
             simp only [List.mem_append] at ht
             rcases ht with ht|ht
             · exact hqavoid (List.mem_of_mem_take ht)
             · exact hqavoid (List.mem_of_mem_drop ht)
            have hmemw:w.length∈lengths:=⟨x,y,hcross,w,rfl,hav⟩
            have hle:=Nat.sInf_le hmemw
            rw [<- hqlen] at hle
            omega
          · have hgt1:e<j-1:=by omega
            have hadjW:G.Adj (q.getVert (e-1)) (q.getVert (j-1)):=hzL
            let w:=(q.take (e-1)).append (Walk.cons hadjW (q.drop (j-1)))
            have hiL:e-1<=q.length:=by dsimp [E] at he; omega
            have hltw:w.length<q.length:=by
             rw [Walk.length_append,Walk.length_cons,Walk.take_length,Walk.drop_length,
              Nat.min_eq_left hiL]
             dsimp [E] at he hj
             omega
            have hav:t∉w.support:=by
             intro ht
             rw [Walk.support_append,Walk.support_cons,Walk.support_take,
              Walk.drop_support_eq_support_drop_min] at ht
             simp only [List.mem_append] at ht
             rcases ht with ht|ht
             · exact hqavoid (List.mem_of_mem_take ht)
             · exact hqavoid (List.mem_of_mem_drop ht)
            have hmemw:w.length∈lengths:=⟨x,y,hcross,w,rfl,hav⟩
            have hle:=Nat.sInf_le hmemw
            rw [<- hqlen] at hle
            omega
     have hvert_inj:∀ i j,i<=E->j<=E->vert i=vert j->i=j:=by
      intro i j hi hj heq
      by_cases hi0:i=0 <;> by_cases hj0:j=0
      · omega
      · have hmem:=q.getVert_mem_support (j-1)
        rw [<- hvert_pos j hj0,<- heq,hi0,hvert0] at hmem
        exact (hqavoid hmem).elim
      · have hmem:=q.getVert_mem_support (i-1)
        rw [<- hvert_pos i hi0,heq,hj0,hvert0] at hmem
        exact (hqavoid hmem).elim
      · have hiL:i-1<=q.length:=by dsimp [E] at hi; omega
        have hjL:j-1<=q.length:=by dsimp [E] at hj; omega
        have:=hginj hiL hjL (by rw [<- hvert_pos i hi0,<- hvert_pos j hj0,heq])
        omega
     have hapex_lt:∀ {i j},i < E->j < E->i < j->apex i=apex j->False:=by
      intro i j hi hj hij heq
      have hgap:j=i+1\/j=i+2\/j=i+3\/i+4<=j:=by omega
      rcases hgap with hj1|hj2|hj3|hj4
      · have h12:G.Adj (apex i) (vert (i+2)):=by
         have h:=(hapex_adj j hj).2.symm
         rw [<- heq] at h
         have:j+1=i+2:=by omega
         simpa [this] using h
        have h02:vert i≠vert (i+2):=by
         intro h
         exact absurd (hvert_inj i (i+2) (by omega) (by omega) h) (by omega)
        exact hno4 (e4 (hapex_adj i hi).1 h12
         ((hedge (i+1) (by omega)).symm) ((hedge i hi).symm) h02
         (hfresh i (i+1) hi (by omega)))
      · have h12:G.Adj (apex i) (vert (i+2)):=by
         have h:=(hapex_adj j hj).1.symm
         rw [<- heq,hj2] at h
         exact h
        have h02:vert i≠vert (i+2):=by
         intro h
         exact absurd (hvert_inj i (i+2) (by omega) (by omega) h) (by omega)
        exact hno4 (e4 (hapex_adj i hi).1 h12
         ((hedge (i+1) (by omega)).symm) ((hedge i hi).symm) h02
         (hfresh i (i+1) hi (by omega)))
      · have h12:G.Adj (apex i) (vert (i+3)):=by
         have h:=(hapex_adj j hj).1.symm
         rw [<- heq,hj3] at h
         exact h
        have h02:vert (i+1)≠vert (i+3):=by
         intro h
         exact absurd (hvert_inj (i+1) (i+3) (by omega) (by omega) h) (by omega)
        exact hno4 (e4 (hapex_adj i hi).2 h12
         ((hedge (i+2) (by omega)).symm) ((hedge (i+1) (by omega)).symm) h02
         (hfresh i (i+2) hi (by omega)))
      · have hadj1:G.Adj (q.getVert i) (apex i):=by
         simpa [hvert_succ] using (hapex_adj i hi).2
        have hadj2:G.Adj (apex i) (q.getVert (j-1)):=by
         have h:=(hapex_adj j hj).1.symm
         rw [<- heq] at h
         simpa [hvert_pos j (by omega)] using h
        let w:=(q.take i).append
         (Walk.cons hadj1 (Walk.cons hadj2 (q.drop (j-1))))
        have hiL:i<=q.length:=by dsimp [E] at hi; omega
        have hltw:w.length<q.length:=by
         rw [Walk.length_append,Walk.length_cons,Walk.length_cons,Walk.take_length,
          Walk.drop_length,Nat.min_eq_left hiL]
         dsimp [E] at hi hj
         omega
        have hav:t∉w.support:=by
         intro ht
         have hor:t∈List.take (i+1) q.support\/t=apex i \/
           t∈List.drop (min (j-1) q.length) q.support:=by
          rw [Walk.support_append,Walk.support_cons,Walk.support_cons,Walk.support_take,
           Walk.drop_support_eq_support_drop_min] at ht
          simpa [List.mem_append,List.tail_cons,List.mem_cons] using ht
         exact hor.elim (fun ht=>hqavoid (List.mem_of_mem_take ht)) (fun ht =>
          ht.elim (fun ht=>hfresh i 0 hi (by dsimp [E]; omega) (ht.symm.trans hvert0))
           (fun ht=>hqavoid (List.mem_of_mem_drop ht)))
        have hmemw:w.length∈lengths:=⟨x,y,hcross,w,rfl,hav⟩
        have hle:=Nat.sInf_le hmemw
        rw [<- hqlen] at hle
        omega
     have hapex_inj:∀ i j,i < E->j < E->apex i=apex j->i=j:=by
      intro i j hi hj heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hij|hij
      · exact hapex_lt hi hj hij heq
      · exact hapex_lt hj hi hij heq.symm
     have hs1:1<=q.length+2:=by omega
     obtain ⟨k,hkge,hkle⟩:=exists_pow_two_between (q.length+2) hs1
     have hk2:2<=k:=by
      have h5:5<=2^k:=by omega
      by_contra hk
      have:k<=1:=by omega
      interval_cases k <;> omega
     let extra:=2^k-(q.length+2)
     have hextra_le:extra<=q.length+2:=by
      dsimp [extra]
      omega
     let m:=min extra E
     have hmE:m<=E:=Nat.min_le_right _ _
     have hapex1:∀ e,e < m->G.Adj (vert e) (apex e) :=
      fun e he=>(hapex_adj e (lt_of_lt_of_le he hmE)).1
     have hapex2:∀ e,e < m->G.Adj (apex e) (vert (e+1)) :=
      fun e he=>((hapex_adj e (lt_of_lt_of_le he hmE)).2).symm
     have hinj_m:∀ i j,i < m->j < m->apex i=apex j->i=j :=
      fun i j hi hj heq =>
       hapex_inj i j (lt_of_lt_of_le hi hmE) (lt_of_lt_of_le hj hmE) heq
     have hfresh_m:∀ i j,i < m->j<=E->apex i≠vert j :=
      fun i j hi hj=>hfresh i j (lt_of_lt_of_le hi hmE) hj
     obtain ⟨lst,hne_lst,hhead,hlast,hchain,hnodup,hlen,hlst⟩ :=
      exists_detour_list vert apex m E hmE hedge hapex1 hapex2 hvert_inj hinj_m hfresh_m
     let w0:=Walk.ofSupport lst hne_lst hchain
     let w:=w0.copy (hhead.trans hvert0) (hlast.trans hvert_y)
     have hwpath:w.IsPath:=by
      rw [Walk.isPath_def,Walk.support_copy,Walk.support_ofSupport]
      exact hnodup
     have hlenw:w.length=E+m:=by
      rw [Walk.length_copy,Walk.length_ofSupport,hlen]
      omega
     have ht_once:t∉lst.tail:=by
      have hsplit:=List.cons_head_tail hne_lst
      rw [hhead.trans hvert0] at hsplit
      rw [<- hsplit] at hnodup
      exact (List.nodup_cons.mp hnodup).1
     by_cases hsmall:extra<=E
     · have hm:m=extra:=Nat.min_eq_left hsmall
       let close:G.Walk y t:=Walk.cons hyt.symm Walk.nil
       have hclose:close.IsPath:=by
        rw [Walk.isPath_def]
        dsimp [close]
        rw [List.nodup_cons]
        refine ⟨by simp [List.mem_singleton,hyt.ne.symm],List.nodup_singleton _⟩
       have hdis:w.support.tail.Disjoint close.support.tail:=by
        dsimp [close]
        rw [Walk.support_copy,Walk.support_ofSupport]
        intro z hz1 hz2
        have hz2':z=t:=by simpa [List.mem_singleton] using hz2
        exact ht_once (hz2'▸hz1)
       have htot:(w.append close).length=2^k:=by
        rw [Walk.length_append,Walk.length_cons,Walk.length_nil,hlenw,hm]
        dsimp [E,extra]
        omega
       exact ⟨k,t,w.append close,hk2,
        hwpath.isCycle_append hclose hdis (Or.inl (by rw [hlenw]; omega)),htot⟩
     · have hextra_eq:extra=E+1:=by
        dsimp [E,extra] at hsmall ⊢
        omega
       have hm:m=E:=Nat.min_eq_right (by rw [hextra_eq]; omega)
       have hmy_vert:∀ j,j<=E->my≠vert j:=by
        intro j hj heqv
        by_cases hj0:j=0
        · exact htmy.ne (by simpa [hj0,hvert0] using heqv.symm)
        · exact hmy_out (by
           rw [heqv,hvert_pos j hj0]
           exact q.getVert_mem_support (j-1))
       have hmy_apex:∀ i,i < E->my≠apex i:=by
        intro i hi heqv
        by_cases hi0:i=0
        · exact hmxmy (by simpa [hapex0,hi0] using heqv.symm)
        · by_cases hilast:i=q.length
          · have h23:G.Adj (q.getVert (q.length-1)) my:=by
             have h:=(hapex_adj i hi).1
             rw [<- heqv,hilast] at h
             simpa [hvert_pos q.length (by omega)] using h
            have h12:G.Adj y (q.getVert (q.length-1)):=by
             have h:=(hedge i (by rw [hilast]; dsimp [E]; omega)).symm
             rw [hilast] at h
             dsimp [E] at hvert_y
             simpa [hvert_y,hvert_pos q.length (by omega)] using h
            have h02:t≠q.getVert (q.length-1):=by
             intro h
             exact hqavoid (h▸q.getVert_mem_support (q.length-1))
            exact hno4 (e4 hyt h12 h23 htmy.symm h02 hmmy.symm)
          · have hadjmy:G.Adj (q.getVert (i-1)) my:=by
             have h:=(hapex_adj i hi).1
             rw [<- heqv] at h
             simpa [hvert_pos i hi0] using h
            let wmy:=(q.take (i-1)).append (Walk.cons hadjmy Walk.nil)
            have hiL:i-1<=q.length:=by dsimp [E] at hi; omega
            have hltw:wmy.length<q.length:=by
             rw [Walk.length_append,Walk.length_cons,Walk.length_nil,Walk.take_length,
              Nat.min_eq_left hiL]
             dsimp [E] at hi
             omega
            have hav:t∉wmy.support:=by
             intro ht
             rw [Walk.support_append,Walk.support_cons,Walk.support_nil,
              Walk.support_take] at ht
             simp only [List.mem_append,List.tail_cons,List.mem_singleton] at ht
             rcases ht with ht|ht
             · exact hqavoid (List.mem_of_mem_take ht)
             · exact htmy.ne ht
            have hmemw:wmy.length∈lengths:=⟨x,my,hcrossy,wmy,rfl,hav⟩
            have hle:=Nat.sInf_le hmemw
            rw [<- hqlen] at hle
            omega
       have hmy_lst:my∉lst:=by
        intro hmy
        rcases hlst my hmy with ⟨j,hj,hjv⟩|⟨i,hi,hia⟩
        · exact hmy_vert j hj hjv
        · exact hmy_apex i (lt_of_lt_of_le hi hmE) hia
       let close:G.Walk y t:=Walk.cons hymy (Walk.cons htmy.symm Walk.nil)
       have hclose:close.IsPath:=by
        rw [Walk.isPath_def]
        dsimp [close]
        rw [List.nodup_cons]
        refine ⟨?_,?_⟩
        · simp [List.mem_cons,List.mem_singleton,hmmy.symm,hyt.ne.symm]
        · rw [List.nodup_cons]
          refine ⟨by simp [List.mem_singleton,htmy.ne.symm],List.nodup_singleton _⟩
       have hdis:w.support.tail.Disjoint close.support.tail:=by
        dsimp [close]
        rw [Walk.support_copy,Walk.support_ofSupport]
        intro z hz1 hz2
        simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz2
        rcases hz2 with hz2|hz2
        · exact hmy_lst (hz2▸List.mem_of_mem_tail hz1)
        · exact ht_once (hz2▸hz1)
       have htot:(w.append close).length=2^k:=by
        rw [Walk.length_append,Walk.length_cons,Walk.length_cons,Walk.length_nil,hlenw,hm]
        dsimp [E]
        have hsum:(q.length+2)+(2^k-(q.length+2))=2^k :=
         Nat.add_sub_of_le hkge
        have hex:2^k-(q.length+2)=q.length+2:=by
         dsimp [extra] at hextra_eq
         dsimp [E] at hextra_eq
         exact hextra_eq
        omega
       exact ⟨k,t,w.append close,hk2,
        hwpath.isCycle_append hclose hdis (Or.inl (by rw [hlenw]; omega)),htot⟩
private lemma isCycle_of_path_edge
  {V:Type} {G:SimpleGraph V}
  {u v:V} (q:G.Walk u v) (hpath:q.IsPath) (hback:G.Adj v u)
  (hlen:1<q.length) :
  (q.append (Walk.cons hback Walk.nil)).IsCycle:=by
 have hret:(Walk.cons hback (Walk.nil:G.Walk u u)).IsPath:=by
  rw [Walk.isPath_def,Walk.support_cons,Walk.support_nil,List.nodup_cons]
  exact ⟨by simp [hback.ne],List.nodup_singleton _⟩
 have hdis:q.support.tail.Disjoint
   (Walk.cons hback (Walk.nil:G.Walk u u)).support.tail:=by
  intro z hzq hzret
  simp only [Walk.support_cons,Walk.support_nil,List.tail_cons,List.mem_singleton] at hzret
  have hcons:=List.cons_head_tail q.support_ne_nil
  rw [q.head_support] at hcons
  have hnodup:=hpath.support_nodup
  rw [<- hcons,List.nodup_cons] at hnodup
  exact hnodup.1 (hzret▸hzq)
 exact hpath.isCycle_append hret hdis (Or.inl hlen)
private lemma isPath_on_cycle
  {V:Type} {G:SimpleGraph V} {s:V} (c:G.Walk s s) (hc:c.IsCycle)
  {i j:ℕ} (hij:i<=j) (hj:j<=c.length-1) :
  ∃ q:G.Walk (c.getVert i) (c.getVert j),q.IsPath/\q.length=j-i /\
   ∀ {n:ℕ},n<=q.length->q.getVert n=c.getVert (i+n):=by
 obtain ⟨q,hqlen,hqget⟩:=walk_between_indices c hij (by omega)
 refine ⟨q,?_,hqlen,hqget⟩
 rw [Walk.isPath_def,List.nodup_iff_injective_get]
 intro a b hab
 have hsupp:q.support.length=q.length+1:=q.length_support
 have ha_le:a.val<=q.length:=by
  have hlt:=a.isLt
  omega
 have hb_le:b.val<=q.length:=by
  have hlt:=b.isLt
  omega
 have hga:q.getVert a.val=q.support.get a :=
  congrFun q.getVert_comp_val_eq_get_support a
 have hgb:q.getVert b.val=q.support.get b :=
  congrFun q.getVert_comp_val_eq_get_support b
 have hgeq:q.getVert a.val=q.getVert b.val:=hga.trans (hab.trans hgb.symm)
 have hceq:c.getVert (i+a.val)=c.getVert (i+b.val):=by rw [<- hqget ha_le,<- hqget hb_le,hgeq]
 have hinj:=hc.getVert_injOn'
  (by rw [Set.mem_ofPred]; omega)
  (by rw [Set.mem_ofPred]; omega) hceq
 exact Fin.ext (show a.val=b.val by omega)
private lemma range_filter_mem_card (U:Finset ℕ) (n:ℕ) (hU:∀ i∈U,i<n) :
  ((List.range n).filter (fun i=>decide (i∈U))).length=U.card:=by
 classical
 induction n generalizing U with
|zero =>
   have hUempty:U=∅:=by
    ext i
    simp only [Finset.notMem_empty,iff_false]
    intro hi
    exact absurd (hU i hi) (by omega)
   simp [hUempty]
|succ n ih =>
   rw [List.range_succ,List.filter_append,List.length_append]
   have hsmall:((List.range n).filter (fun i=>decide (i∈U))).length =
     ((List.range n).filter (fun i=>decide (i∈U.erase n))).length:=by
    congr 1
    refine List.filter_congr ?_
    intro i hi
    have hi':i<n:=by simpa using hi
    simp [Finset.mem_erase,show i≠n by omega]
   have hlt:∀ i∈U.erase n,i<n:=by
    intro i hi
    have hiU:i∈U:=Finset.mem_of_mem_erase hi
    have hine:i≠n:=(Finset.mem_erase.mp hi).1
    have:=hU i hiU
    omega
   have ih':=ih (U.erase n) hlt
   rw [hsmall,ih']
   by_cases hn:n∈U
   · have hcard:(U.erase n).card+1=U.card:=Finset.card_erase_add_one hn
     have hfilter:(([n]:List ℕ).filter (fun i=>decide (i∈U))).length=1:=by simp [hn]
     omega
   · have herase:U.erase n=U:=Finset.erase_eq_of_notMem hn
     have hfilter:(([n]:List ℕ).filter (fun i=>decide (i∈U))).length=0:=by simp [hn]
     rw [herase]
     omega
private lemma exists_selective_prefix
  {V:Type} {G:SimpleGraph V}
  (vert apex:ℕ->V) (expand:ℕ->Bool) (n:ℕ)
  (hedge:∀ i,i < n->G.Adj (vert i) (vert (i+1)))
  (hapex1:∀ i,i < n->expand i=true->G.Adj (vert i) (apex i))
  (hapex2:∀ i,i < n->expand i=true->G.Adj (apex i) (vert (i+1)))
  (hvert:∀ i j,i<=n->j<=n->vert i=vert j->i=j)
  (hfresh:∀ i j,i < n->expand i=true->j<=n->apex i≠vert j)
  (hapexinj:∀ i j,i < n->j < n->expand i=true->expand j=true ->
   apex i=apex j->i=j) :
  ∃ lst:List V,∃ (hne:lst≠[]),
   lst.head hne=vert 0/\lst.getLast hne=vert n/\lst.IsChain G.Adj/\lst.Nodup /\
    lst.length=n+1+((List.range n).filter expand).length /\
    ∀ z∈lst,(∃ i,i<=n/\z=vert i) \/
     (∃ i,i<n/\expand i=true/\z=apex i):=by
 induction n with
|zero =>
   refine ⟨[vert 0],by simp,by simp,by simp,?_,by simp,by simp,?_⟩
   · exact List.isChain_singleton _
   · intro z hz
     simp only [List.mem_singleton] at hz
     exact Or.inl ⟨0,le_rfl,hz⟩
|succ n ih =>
   obtain ⟨lst,hne,hhead,hlast,hchain,hnodup,hlen,hmem⟩:=ih
    (fun i hi=>hedge i (Nat.lt_succ_of_lt hi))
    (fun i hi hex=>hapex1 i (Nat.lt_succ_of_lt hi) hex)
    (fun i hi hex=>hapex2 i (Nat.lt_succ_of_lt hi) hex)
    (fun i j hi hj heq=>hvert i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) heq)
    (fun i j hi hex hj =>
     hfresh i j (Nat.lt_succ_of_lt hi) hex (Nat.le_succ_of_le hj))
    (fun i j hi hj hexi hexj heq =>
     hapexinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hexi hexj heq)
   have hcount:((List.range (n+1)).filter expand).length =
     ((List.range n).filter expand).length+if expand n then 1 else 0:=by
    rw [List.range_succ,List.filter_append,List.length_append]
    cases hexp:expand n <;> simp [hexp]
   cases hexp:expand n with
  |true =>
     have hnap:apex n≠vert (n+1):=hfresh n (n+1) (by omega) hexp (by omega)
     have hadd:([apex n,vert (n+1)]:List V).Nodup:=by simp [hnap]
     let lst':=lst ++ [apex n,vert (n+1)]
     have hne':lst'≠[]:=by simp [lst']
     have hfreshA:apex n∉lst:=by
      intro hz
      rcases hmem _ hz with ⟨i,hi,hzi⟩|⟨i,hi,hex,hzi⟩
      · exact hfresh n i (by omega) hexp (le_trans hi (Nat.le_succ _)) hzi
      · exact (ne_of_lt hi)
         (hapexinj i n (Nat.lt_succ_of_lt hi) (by omega) hex hexp hzi.symm)
     have hfreshV:vert (n+1)∉lst ++ [apex n]:=by
      intro hz
      simp only [List.mem_append,List.mem_singleton] at hz
      rcases hz with hz|hz
      · rcases hmem _ hz with ⟨i,hi,hzi⟩|⟨i,hi,hex,hzi⟩
        · have heqi:=hvert i (n+1) (Nat.le_succ_of_le hi) (by omega) hzi.symm
          omega
        · exact hfresh i (n+1) (Nat.lt_succ_of_lt hi) hex (by omega) hzi.symm
      · exact hnap hz.symm
     refine ⟨lst',hne',?_,?_,?_,?_,?_,?_⟩
     · simpa [lst',List.head_append_of_ne_nil hne] using hhead
     · simp [lst']
     · refine hchain.append ?_ ?_
       · rw [List.isChain_cons_cons]
         exact ⟨hapex2 n (by omega) hexp,List.isChain_singleton _⟩
       · intro a ha b hb
         have ha':vert n=a:=by simpa [List.getLast?_eq_some_getLast hne,hlast] using ha
         have hb':apex n=b:=by simpa [List.head?_cons] using hb
         rw [<- ha',<- hb']
         exact hapex1 n (by omega) hexp
     · refine hnodup.append hadd ?_
       intro z hz1 hz2
       simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz2
       rcases hz2 with hz2|hz2
       · exact hfreshA (hz2▸hz1)
       · exact hfreshV (List.mem_append_left _ (hz2▸hz1))
     · dsimp [lst']
       rw [List.length_append,hlen,hcount,hexp]
       simp
       omega
     · intro z hz
       dsimp [lst'] at hz
       simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,
        or_false] at hz
       rcases hz with hz|hz|hz
       · rcases hmem z hz with ⟨i,hi,hzi⟩|⟨i,hi,hex,hzi⟩
         · exact Or.inl ⟨i,Nat.le_succ_of_le hi,hzi⟩
         · exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,hex,hzi⟩
       · exact Or.inr ⟨n,by omega,hexp,hz⟩
       · exact Or.inl ⟨n+1,le_rfl,hz⟩
  |false =>
     let lst':=lst ++ [vert (n+1)]
     have hne':lst'≠[]:=by simp [lst']
     have hfreshV:vert (n+1)∉lst:=by
      intro hz
      rcases hmem _ hz with ⟨i,hi,hzi⟩|⟨i,hi,hex,hzi⟩
      · have heqi:=hvert i (n+1) (Nat.le_succ_of_le hi) (by omega) hzi.symm
        omega
      · exact hfresh i (n+1) (Nat.lt_succ_of_lt hi) hex (by omega) hzi.symm
     refine ⟨lst',hne',?_,?_,?_,?_,?_,?_⟩
     · simpa [lst',List.head_append_of_ne_nil hne] using hhead
     · simp [lst']
     · refine hchain.append (List.isChain_singleton _) ?_
       intro a ha b hb
       have ha':vert n=a:=by simpa [List.getLast?_eq_some_getLast hne,hlast] using ha
       have hb':vert (n+1)=b:=by simpa [List.head?_singleton] using hb
       rw [<- ha',<- hb']
       exact hedge n (by omega)
     · refine hnodup.append (by simp) ?_
       intro z hz1 hz2
       simp only [List.mem_singleton] at hz2
       exact hfreshV (hz2▸hz1)
     · dsimp [lst']
       rw [List.length_append,hlen,hcount,hexp]
       simp
       omega
     · intro z hz
       dsimp [lst'] at hz
       simp only [List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hz
       rcases hz with hz|hz
       · rcases hmem z hz with ⟨i,hi,hzi⟩|⟨i,hi,hex,hzi⟩
         · exact Or.inl ⟨i,Nat.le_succ_of_le hi,hzi⟩
         · exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,hex,hzi⟩
       · exact Or.inl ⟨n+1,le_rfl,hz⟩
private lemma longPath_on_cycle
  {V:Type} {G:SimpleGraph V} {s:V} (c:G.Walk s s) (hc:c.IsCycle)
  {i:ℕ} (hi:i+2<=c.length-1) :
  ∃ q:G.Walk (c.getVert (i+2)) (c.getVert i),q.IsPath/\q.length=c.length-2:=by
 obtain ⟨q1,hq1len,hq1get⟩ :=
  walk_between_indices c (by omega:i+2<=c.length) (le_rfl:c.length<=c.length)
 have hend:c.getVert c.length=c.getVert 0:=by rw [Walk.getVert_length,Walk.getVert_zero]
 let q1c:G.Walk (c.getVert (i+2)) (c.getVert 0):=q1.copy rfl hend
 obtain ⟨q2,hq2,hq2len,hq2get⟩ :=
  isPath_on_cycle c hc (by omega:0<= i) (by omega:i<=c.length-1)
 let q:=q1c.append q2
 have hq1c:q1c.length=q1.length:=by rw [Walk.length_copy]
 have hq2i:q2.length=i:=by rw [hq2len,Nat.sub_zero]
 have hlen:q.length=c.length-2:=by
  rw [Walk.length_append,hq1c,hq1len,hq2i]
  omega
 refine ⟨q,?_,hlen⟩
 rw [Walk.isPath_def,List.nodup_iff_injective_get]
 intro a b hab
 have hsupp:q.support.length=q.length+1:=q.length_support
 have ha_le:a.val<=q.length:=by
  have hlt:=a.isLt
  omega
 have hb_le:b.val<=q.length:=by
  have hlt:=b.isLt
  omega
 have hga:q.getVert a.val=q.support.get a :=
  congrFun q.getVert_comp_val_eq_get_support a
 have hgb:q.getVert b.val=q.support.get b :=
  congrFun q.getVert_comp_val_eq_get_support b
 have hgeq:q.getVert a.val=q.getVert b.val:=hga.trans (hab.trans hgb.symm)
 let idx:ℕ->ℕ:=fun k =>
  if k<q1.length then i+2+k else k-q1.length
 have hql:q.length=q1.length+i:=by rw [Walk.length_append,hq1c,hq2i]
 have hidx_vert:∀ k,k<=q.length->q.getVert k=c.getVert (idx k):=by
  intro k hk
  by_cases hk1:k<q1.length
  · have hk1c:k<q1c.length:=by rwa [hq1c]
    rw [Walk.getVert_append,if_pos hk1c,Walk.getVert_copy,hq1get (le_of_lt hk1)]
    simp [idx,hk1]
  · have hk1c:¬ k<q1c.length:=by rwa [hq1c]
    rw [Walk.getVert_append,if_neg hk1c]
    have hk2:k-q1.length<=q2.length:=by
     rw [hq2i]
     omega
    have hsub:k-q1c.length=k-q1.length:=by rw [hq1c]
    rw [hsub,hq2get hk2]
    simp [idx,hk1,Nat.zero_add]
 have hidx_le:∀ k,k<=q.length->idx k<=c.length-1:=by
  intro k hk
  by_cases hk1:k<q1.length
  · have hidxk:idx k=i+2+k:=by simp only [idx,if_pos hk1]
    rw [hidxk]
    have hk1':k<c.length-(i+2):=by rwa [hq1len] at hk1
    omega
  · have hidxk:idx k=k-q1.length:=by simp only [idx,if_neg hk1]
    rw [hidxk]
    omega
 have hidx_inj:idx a.val=idx b.val->a.val=b.val:=by
  intro heq
  by_cases ha1:a.val<q1.length <;> by_cases hb1:b.val<q1.length
  · have:i+2+a.val=i+2+b.val:=by simpa [idx,ha1,hb1] using heq
    omega
  · have hleft:i+2<= idx a.val:=by simpa [idx,ha1]
    have hright:idx b.val<= i:=by
     have:b.val-q1.length<= i:=by omega
     simpa [idx,hb1] using this
    omega
  · have hleft:idx a.val<= i:=by
     have:a.val-q1.length<= i:=by omega
     simpa [idx,ha1] using this
    have hright:i+2<= idx b.val:=by simpa [idx,hb1]
    omega
  · have:a.val-q1.length=b.val-q1.length:=by simpa [idx,ha1,hb1] using heq
    omega
 have hvidx:c.getVert (idx a.val)=c.getVert (idx b.val):=by rw [<- hidx_vert a.val ha_le,<- hidx_vert b.val hb_le,hgeq]
 have heqidx:=hc.getVert_injOn'
  (by rw [Set.mem_ofPred]; exact hidx_le a.val ha_le)
  (by rw [Set.mem_ofPred]; exact hidx_le b.val hb_le) hvidx
 exact Fin.ext (hidx_inj heqidx)
private lemma isCycle_of_path_apex
  {V:Type} {G:SimpleGraph V}
  {u v z:V} (q:G.Walk u v) (hpath:q.IsPath) (hlen:0<q.length)
  (hvz:G.Adj v z) (hzu:G.Adj z u) (hfresh:z∉q.support) :
  (q.append (Walk.cons hvz (Walk.cons hzu Walk.nil))).IsCycle:=by
 have hvu:u≠v:=by
  intro hvu
  have hstart:q.getVert q.length=u:=by rw [Walk.getVert_length,hvu]
  have:=(hpath.getVert_eq_start_iff (le_rfl:q.length<=q.length)).mp hstart
  omega
 have hret_nodup:([v,z,u]:List V).Nodup:=by
  rw [List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,List.nodup_singleton _⟩
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact hvz.ne rfl
    · exact hvu.symm rfl
  · intro h
    simp only [List.mem_singleton] at h
    exact hzu.ne h
 have hret:(Walk.cons hvz (Walk.cons hzu Walk.nil)).IsPath:=by
  rw [Walk.isPath_def,Walk.support_cons,Walk.support_cons,Walk.support_nil]
  exact hret_nodup
 have hdis:q.support.tail.Disjoint
   (Walk.cons hvz (Walk.cons hzu Walk.nil)).support.tail:=by
  intro x hxq hxret
  simp only [Walk.support_cons,Walk.support_nil,List.tail_cons,List.mem_cons,
   List.not_mem_nil,or_false] at hxret
  rcases hxret with rfl|rfl
  · exact hfresh (List.mem_of_mem_tail hxq)
  · have hcons:=List.cons_head_tail q.support_ne_nil
    rw [q.head_support] at hcons
    have hnodup:=hpath.support_nodup
    rw [<- hcons,List.nodup_cons] at hnodup
    exact hnodup.1 hxq
 exact hpath.isCycle_append hret hdis (Or.inr (by
  rw [Walk.length_cons,Walk.length_cons,Walk.length_nil]
  omega))
theorem clawS
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hmin:3<=G.minDegree)
  (hclaw:∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c ->
   a≠b->a≠c->b≠c->G.Adj a b\/G.Adj a c\/G.Adj b c)
  {w0:V} (c:G.Walk w0 w0) (hc:c.IsCycle) (k:ℕ)
  (hk:2<=k) (hs4:4<=c.length) (hle:c.length<=2^k)
  (hwindow:2^k<=c.length+(c.length+1)/2)
  (hshortest:∀ (w':V) (c':G.Walk w' w'),c'.IsCycle->4<=c'.length ->
   c.length<=c'.length) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 classical
 let s:=c.length
 have hlen_c:c.length=s:=rfl
 by_cases hpow:s=2^k
 · exact ⟨k,w0,c,hk,hc,hpow⟩
 · have hs4eq_of_small:¬ 5<=s->c.length=4:=by
    intro hlt
    have:s=4:=by omega
    rw [hlen_c]
    exact this
   have hs5s:5<=s:=by
    by_contra hlt
    have hs4eq:c.length=4:=hs4eq_of_small hlt
    have hw:2^k<=6:=by
     have hwin:=hwindow
     rw [hs4eq] at hwin
     omega
    have hk2:k=2:=by
     have hlt3:k<3:=by
      by_contra hk3
      have h3:3<=k:=by omega
      have h8:2^3<=2^k:=Nat.pow_le_pow_right (by decide:0<2) h3
      have:(8:ℕ)<=2^k:=by simpa using h8
      omega
     have hge:2<=k:=hk
     omega
    exact hpow (by rw [<- hlen_c,hs4eq,hk2]; decide)
   have h4:¬ ∃ (v:V) (p:G.Walk v v),p.IsCycle/\p.length=4:=by
    intro ⟨v,p,hp,hlen4⟩
    have hsle:s<=p.length:=hshortest _ p hp (by omega)
    omega
   have hshort:∀ {v:V} {p:G.Walk v v},p.IsCycle->5<=p.length->s<=p.length:=by
    intro v p hp h5
    exact hshortest _ p hp (by omega)
   have hforbid {v:V} (p:G.Walk v v) (hp:p.IsCycle)
     (hlen:p.length=4\/5<=p.length/\p.length<s):False:=by
    rcases hlen with hlen|⟨hge,hlt⟩
    · exact h4 ⟨v,p,hp,hlen⟩
    · have:=hshort hp hge
      omega
   let vert:ℕ->V:=fun i=>c.getVert (i%s)
   have hvert_lt:∀ i,i < s->vert i=c.getVert i:=by
    intro i hi
    simp [vert,Nat.mod_eq_of_lt hi]
   have hvert_inj:∀ i j,i < s->j < s->vert i=vert j->i=j:=by
    intro i j hi hj heq
    have heq':c.getVert i=c.getVert j:=by rw [<- hvert_lt i hi,<- hvert_lt j hj,heq]
    have:=hc.getVert_injOn'
     (by rw [Set.mem_ofPred]; omega)
     (by rw [Set.mem_ofPred]; omega) heq'
    omega
   have hnext:∀ i,i < s->G.Adj (vert i) (vert ((i+1)%s)):=by
    intro i hi
    have hadj:=c.adj_getVert_succ (by rw [hlen_c]; omega:i<c.length)
    by_cases hlast:i+1<s
    · have hmod:(i+1)%s=i+1:=Nat.mod_eq_of_lt hlast
      rw [hmod,hvert_lt i hi,hvert_lt (i+1) hlast]
      exact hadj
    · have his:i+1=s:=by omega
      have hmod:(i+1)%s=0:=by rw [his,Nat.mod_self]
      have hs_len:s=c.length:=rfl
      have hget:c.getVert (i+1)=c.getVert 0:=by rw [his,hs_len,Walk.getVert_length,Walk.getVert_zero]
      rw [hvert_lt i hi,hmod,hvert_lt 0 (by omega),<- hget]
      exact hadj
   have hchord_free:∀ i j,i < s->j < s->j≠(i+1)%s->i≠(j+1)%s ->
     i≠j->¬ G.Adj (vert i) (vert j):=by
    intro i j hi hj hnotF hnotB hne hadj
    have haux:∀ i j,i < s->j < s->i < j->j≠(i+1)%s->i≠(j+1)%s ->
      ¬ G.Adj (vert i) (vert j):=by
     intro i j hi hj hij hnotF hnotB hadj
     have hi1:i+1<s:=by omega
     have hstep:(i+1)%s=i+1:=Nat.mod_eq_of_lt hi1
     have hd_ge:2<=j-i:=by
      have:j≠i+1:=by simpa [hstep] using hnotF
      omega
     have hd_le:j-i<=s-2:=by
      by_contra hgt
      have:j-i=s-1:=by omega
      have hiz:i=0/\j=s-1:=by omega
      rcases hiz with ⟨hi0,hj0⟩
      have hback:i=(j+1)%s:=by
       rw [hi0,hj0]
       have:s-1+1=s:=by omega
       rw [this,Nat.mod_self]
      exact hnotB hback
     have hadj':G.Adj (c.getVert i) (c.getVert j):=by
      rw [<- hvert_lt i hi,<- hvert_lt j hj]
      exact hadj
     by_cases hd2:j-i=2
     · have hj2:j=i+2:=by omega
       have hi2:i+2<=c.length-1:=by
        rw [hlen_c]
        omega
       obtain ⟨q,hq,hqlen⟩:=longPath_on_cycle c hc hi2
       have hback:G.Adj (c.getVert i) (c.getVert (i+2)):=by simpa [hj2] using hadj'
       have hlong:1<q.length:=by rw [hqlen,hlen_c]; omega
       have hcyc:=isCycle_of_path_edge q hq hback hlong
       have hlenp:(q.append (Walk.cons hback Walk.nil)).length=s-1:=by
        rw [Walk.length_append,Walk.length_cons,Walk.length_nil,hqlen,hlen_c]
        omega
       by_cases hs5eq:s=5
       · exact hforbid _ hcyc (Or.inl (by rw [hlenp,hs5eq]))
       · exact hforbid _ hcyc (Or.inr ⟨by rw [hlenp]; omega,by rw [hlenp]; omega⟩)
     · have hd3:3<=j-i:=by omega
       have hjle:j<=c.length-1:=by rw [hlen_c]; omega
       obtain ⟨q,hq,hqlen,_⟩:=isPath_on_cycle c hc (by omega:i<=j) hjle
       have hback:G.Adj (c.getVert j) (c.getVert i):=hadj'.symm
       have hlong:1<q.length:=by rw [hqlen]; omega
       have hcyc:=isCycle_of_path_edge q hq hback hlong
       have hlenp:(q.append (Walk.cons hback Walk.nil)).length=j-i+1:=by rw [Walk.length_append,Walk.length_cons,Walk.length_nil,hqlen]
       by_cases hlen4:j-i+1=4
       · exact hforbid _ hcyc (Or.inl (by rw [hlenp]; exact hlen4))
       · exact hforbid _ hcyc
          (Or.inr ⟨by rw [hlenp]; omega,by rw [hlenp]; omega⟩)
    rcases lt_trichotomy i j with hij|hij|hij
    · exact haux i j hi hj hij hnotF hnotB hadj
    · exact hne hij
    · exact haux j i hj hi hij hnotB hnotF hadj.symm
   let P:ℕ->Prop:=fun i =>
    ∃ z:V,(∀ t,t < s->z≠vert t)/\G.Adj (vert i) z /\
     G.Adj z (vert ((i+1)%s))
   haveI:DecidablePred P:=fun _=>Classical.propDecidable _
   have hdegv:∀ v:V,3<=G.degree v:=fun v=>le_trans hmin (G.minDegree_le_degree v)
   have hprev_next:∀ i,i < s->((i+s-1)%s+1)%s=i:=by
    intro i hi
    have hshift:i+s-1+1=i+s:=by omega
    calc
     ((i+s-1)%s+1)%s
      = ((i+s-1)%s+1%s)%s:=by rw [Nat.mod_eq_of_lt (by omega:1<s)]
     _=(i+s-1+1)%s:=by rw [<- Nat.add_mod]
     _=(i+s)%s:=by rw [hshift]
     _=i:=by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hi]
   have hprev_ne:∀ i,i < s->(i+s-1)%s≠(i+1)%s:=by
    intro i hi h
    have hsum:i+s-1=i+(s-1):=by omega
    have hcong:i+(s-1) ≡ i+1 [MOD s]:=by
     rw [<- hsum]
     exact h
    have hab:s-1 ≡ 1 [MOD s]:=Nat.ModEq.add_left_cancel' i hcong
    change (s-1)%s=1%s at hab
    rw [Nat.mod_eq_of_lt (by omega:s-1<s),Nat.mod_eq_of_lt (by omega:1 < s)] at hab
    omega
   have hnext_ne_i:∀ i,i < s->(i+1)%s≠i:=by
    intro i hi h
    by_cases hlast:i+1<s
    · rw [Nat.mod_eq_of_lt hlast] at h
      omega
    · have his:i+1=s:=by omega
      rw [his,Nat.mod_self] at h
      omega
   have htri_vertex:∀ i,i < s->P i\/P ((i+s-1)%s):=by
    intro i hi
    set prev:ℕ:=(i+s-1)%s
    set nxtv:ℕ:=(i+1)%s
    have hprev_lt:prev<s:=Nat.mod_lt _ (by omega)
    have hnxt_lt:nxtv<s:=Nat.mod_lt _ (by omega)
    have hprev_adj:G.Adj (vert i) (vert prev):=by
     have hback:(prev+1)%s=i:=by simpa [prev] using hprev_next i hi
     have hadj:=(hnext prev hprev_lt).symm
     simpa [hback] using hadj
    have hnxt_adj:G.Adj (vert i) (vert nxtv):=by simpa [nxtv] using hnext i hi
    have hcard:3<=(nbh G (vert i)).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdegv (vert i)
    have hpair:({vert prev,vert nxtv}:Finset V).card<=2:=by
     have hle:=Finset.card_insert_le (vert prev) ({vert nxtv}:Finset V)
     simp at hle
     omega
    have hle:=le_card_sdiff_add_card (nbh G (vert i))
     ({vert prev,vert nxtv}:Finset V)
    have hpos:0<((nbh G (vert i)) \
      ({vert prev,vert nxtv}:Finset V)).card:=by
     omega
    obtain ⟨x,hx⟩:=Finset.card_pos.mp hpos
    have hxadj:G.Adj (vert i) x :=
     (mNb G (vert i) x).mp (Finset.mem_sdiff.mp hx).1
    have hxout:x∉({vert prev,vert nxtv}:Finset V):=(Finset.mem_sdiff.mp hx).2
    have hx_prev:x≠vert prev:=by
     intro h
     exact hxout (by simp [h])
    have hx_next:x≠vert nxtv:=by
     intro h
     exact hxout (by simp [h])
    have hx_off:∀ t,t < s->x≠vert t:=by
     intro t ht heq
     have ht_ne:t≠i:=by
      intro h
      exact G.irrefl (h▸heq▸hxadj)
     have ht_prev:t≠prev:=by
      intro h
      exact hx_prev (h▸heq)
     have ht_next:t≠nxtv:=by
      intro h
      exact hx_next (h▸heq)
     have hnotF:t≠(i+1)%s:=by simpa [nxtv] using ht_next
     have hnotB:i≠(t+1)%s:=by
      intro h
      have hstep:(t+1)%s=(prev+1)%s:=by
       rw [<- h]
       simpa [prev] using (hprev_next i hi).symm
      have hinv:t=prev:=by
       have hcong:t+1 ≡ prev+1 [MOD s]:=hstep
       have hab:t ≡ prev [MOD s]:=Nat.ModEq.add_right_cancel' 1 hcong
       change t%s=prev%s at hab
       rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hprev_lt] at hab
       exact hab
      exact ht_prev hinv
     exact hchord_free i t hi ht hnotF hnotB ht_ne.symm (heq▸hxadj)
    have hdist:vert prev≠vert nxtv:=by
     intro h
     exact hprev_ne i hi (by simpa [prev,nxtv] using hvert_inj _ _ hprev_lt hnxt_lt h)
    have hclaw_i:=hclaw (vert i) (vert prev) (vert nxtv) x hprev_adj hnxt_adj hxadj
     hdist hx_prev.symm hx_next.symm
    rcases hclaw_i with hpn|hxp|hxn
    · have hnotF:nxtv≠(prev+1)%s:=by
       rw [hprev_next i hi]
       simpa [prev,nxtv] using hnext_ne_i i hi
      have hnotB:prev≠(nxtv+1)%s:=by
       intro h
       have hleft:prev=(i+2)%s:=by
        have hstepn:((i+1)%s+1)%s=(i+2)%s:=by
         calc
          ((i+1)%s+1)%s
           = ((i+1)%s+1%s)%s:=by rw [Nat.mod_eq_of_lt (by omega:1<s)]
          _=(i+1+1)%s:=by rw [<- Nat.add_mod]
          _=(i+2)%s:=rfl
        simpa [prev,nxtv,hstepn] using h
       have hsum:i+s-1=i+(s-1):=by omega
       have hcong:i+(s-1) ≡ i+2 [MOD s]:=by
        rw [<- hsum]
        show (i+s-1)%s=(i+2)%s
        simpa [prev] using hleft
       have hab:s-1 ≡ 2 [MOD s]:=Nat.ModEq.add_left_cancel' i hcong
       change (s-1)%s=2%s at hab
       rw [Nat.mod_eq_of_lt (by omega:s-1<s),
        Nat.mod_eq_of_lt (by omega:2<s)] at hab
       omega
      exact (hchord_free prev nxtv hprev_lt hnxt_lt hnotF hnotB
       (hprev_ne i hi) hpn).elim
    · refine Or.inr ?_
      have hP:P prev:=⟨x,hx_off,hxp,by simpa [hprev_next i hi,prev] using hxadj.symm⟩
      simpa [prev] using hP
    · exact Or.inl ⟨x,hx_off,hxadj,by simpa [nxtv] using hxn.symm⟩
   let tri:Finset ℕ:=(Finset.range s).filter (fun i=>P i)
   let rest:Finset ℕ:=Finset.range s \ tri
   have hrest_sep:∀ i∈rest,(i+1)%s∉rest:=by
    intro i hi hmem
    have hi_lt:i<s:=Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
    have hiP:¬ P i:=by
     intro hP
     exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt,hP⟩)
    have hnxt_lt:(i+1)%s<s:=Nat.mod_lt _ (by omega)
    have hnxtP:¬ P ((i+1)%s):=by
     intro hP
     exact (Finset.mem_sdiff.mp hmem).2
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnxt_lt,hP⟩)
    rcases htri_vertex ((i+1)%s) hnxt_lt with hP|hP
    · exact hnxtP hP
    · have hprev:(((i+1)%s)+s-1)%s=i:=by
       have hsum:(i+1)%s+s-1=(i+1)%s+(s-1):=by omega
       calc
        (((i+1)%s)+s-1)%s
         = ((i+1)%s+(s-1))%s:=by rw [hsum]
        _=((i+1)%s+(s-1)%s)%s:=by rw [Nat.mod_eq_of_lt (by omega:s-1<s)]
        _=(i+1+(s-1))%s:=by rw [<- Nat.add_mod]
        _=(i+s)%s:=by
         have:i+1+(s-1)=i+s:=by omega
         rw [this]
        _=i:=by
         rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,
          Nat.mod_eq_of_lt hi_lt]
      rw [hprev] at hP
      exact hiP hP
   have htri_ge:2^k-s<=tri.card:=by
    have hsub:tri⊆Finset.range s:=Finset.filter_subset _ _
    have hsum:rest.card+tri.card=s:=by simpa [rest,Finset.card_range] using Finset.card_sdiff_add_card_eq_card hsub
    let dom:=rest.product (Finset.range 2)
    let f:ℕ × ℕ->ℕ:=fun p=>if p.2=0 then p.1 else (p.1+1)%s
    have hmap:Set.MapsTo f (dom:Set (ℕ × ℕ)) (Finset.range s):=by
     intro p hp
     obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
     have hip:p.1<s:=Finset.mem_range.mp (Finset.mem_sdiff.mp hp1).1
     by_cases h0:p.2=0
     · exact Finset.mem_range.mpr (by simpa [f,h0] using hip)
     · exact Finset.mem_range.mpr (by
        simp [f,h0]
        exact Nat.mod_lt _ (by omega))
    have hinj:Set.InjOn f (dom:Set (ℕ × ℕ)):=by
     intro p hp q hq heq
     obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
     obtain ⟨hq1,hq2⟩:=Finset.mem_product.mp hq
     have hp2v:p.2=0\/p.2=1:=by
      have:=Finset.mem_range.mp hp2
      omega
     have hq2v:q.2=0\/q.2=1:=by
      have:=Finset.mem_range.mp hq2
      omega
     rcases hp2v with hp0|hp1v <;> rcases hq2v with hq0|hq1v
     · exact Prod.ext (by simpa [f,hp0,hq0] using heq) (by rw [hp0,hq0])
     · have heqi:p.1=(q.1+1)%s:=by simpa [f,hp0,hq1v] using heq
       exact (hrest_sep q.1 hq1 (by simpa [heqi] using hp1)).elim
     · have heqi:(p.1+1)%s=q.1:=by simpa [f,hp1v,hq0] using heq
       exact (hrest_sep p.1 hp1 (heqi▸hq1)).elim
     · have heqi:(p.1+1)%s=(q.1+1)%s:=by simpa [f,hp1v,hq1v] using heq
       have hip:p.1<s:=Finset.mem_range.mp (Finset.mem_sdiff.mp hp1).1
       have hiq:q.1<s:=Finset.mem_range.mp (Finset.mem_sdiff.mp hq1).1
       have hpeq:p.1=q.1:=by
        have hcong:p.1+1 ≡ q.1+1 [MOD s]:=heqi
        have hab:p.1 ≡ q.1 [MOD s]:=Nat.ModEq.add_right_cancel' 1 hcong
        change p.1%s=q.1%s at hab
        rw [Nat.mod_eq_of_lt hip,Nat.mod_eq_of_lt hiq] at hab
        exact hab
       exact Prod.ext hpeq (by rw [hp1v,hq1v])
    have hle:=Finset.card_le_card_of_injOn f hmap hinj
    have hdom:dom.card=rest.card*2:=by simp [dom,Finset.card_product,Finset.card_range]
    rw [hdom,Finset.card_range] at hle
    have hrest_le:rest.card<=s/2 :=
     (Nat.le_div_iff_mul_le (by omega:0<2)).mpr hle
    have hhalf:(s+1)/2<=tri.card:=by
     have hsum':tri.card=s-rest.card:=by
      have hsum:=hsum
      omega
     rcases Nat.mod_two_eq_zero_or_one s with h0|h1
     · have hceil:(s+1)/2=s/2:=by omega
       have hsub:s-s/2=s/2:=by omega
       omega
     · have hceil:(s+1)/2=s/2+1:=by omega
       have hsub:s-s/2=s/2+1:=by omega
       omega
    have hneed:2^k-s<=(s+1)/2 :=
     (Nat.sub_le_iff_le_add).mpr (by simpa [hlen_c,Nat.add_comm] using hwindow)
    omega
   obtain ⟨U,hUsub,hUcard⟩ :=
    Finset.exists_subset_card_eq (s:=tri) (n:=2^k-s) htri_ge
   have hUlt:U.card<(Finset.range s).card:=by
    rw [hUcard,Finset.card_range]
    have hwin:2^k<=s+(s+1)/2:=by simpa [hlen_c] using hwindow
    have hlt:s+(s+1)/2<s+s:=by omega
    omega
   obtain ⟨r,hr,hrU⟩:=Finset.exists_mem_notMem_of_card_lt_card hUlt
   have hrlt:r < s:=Finset.mem_range.mp hr
   have hex:∀ i,i∈U->P i:=fun i hi=>(Finset.mem_filter.mp (hUsub hi)).2
   let apex:ℕ->V:=fun i=>if h:i∈U then Classical.choose (hex i h) else vert 0
   have hapex_spec (i:ℕ) (hi:i∈U) :
     (∀ t,t < s->apex i≠vert t)/\G.Adj (vert i) (apex i) /\
      G.Adj (apex i) (vert ((i+1)%s)):=by
    simpa [apex,hi] using Classical.choose_spec (hex i hi)
   have hmem_lt:∀ i∈U,i<s:=fun i hi =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hUsub hi)).1
   have hconflict:∀ i j,i∈U->j∈U->i < j->apex i=apex j->False:=by
    intro i j hi hj hij heq
    have hi_lt:=hmem_lt i hi
    have hj_lt:=hmem_lt j hj
    have hsi:=hapex_spec i hi
    have hsj:=hapex_spec j hj
    have hsj1:G.Adj (vert j) (apex i):=by simpa [<- heq] using hsj.2.1
    have hsj2:G.Adj (apex i) (vert ((j+1)%s)):=by simpa [<- heq] using hsj.2.2
    by_cases h1:j=i+1
    · have h02:vert i≠vert ((i+2)%s):=by
       intro h
       have hidx:(i+2)%s≠i:=by
        intro hidx
        have hcong:i+2 ≡ i [MOD s]:=by
         have:(i+2)%s=i%s:=by rw [hidx,Nat.mod_eq_of_lt hi_lt]
         exact this
        have hab:2 ≡ 0 [MOD s]:=Nat.ModEq.add_left_cancel' i hcong
        change 2%s=0%s at hab
        rw [Nat.mod_eq_of_lt (by omega:2<s),Nat.zero_mod] at hab
        omega
       exact hidx (hvert_inj i _ hi_lt (Nat.mod_lt _ (by omega)) h).symm
      have h01:G.Adj (vert i) (vert (i+1)):=by
       have:(i+1)%s=i+1:=Nat.mod_eq_of_lt (by omega)
       simpa [this] using hnext i hi_lt
      have h12:G.Adj (vert (i+1)) (vert ((i+2)%s)) :=
       hnext (i+1) (by omega)
      have h23:G.Adj (vert ((i+2)%s)) (apex i):=by
       have:(j+1)%s=(i+2)%s:=by rw [h1]
       simpa [this] using hsj2.symm
      exact h4 (e4 h01 h12 h23 hsi.2.1.symm h02
       ((hsi.1 (i+1) (by omega)).symm))
    · by_cases h2:j=i+2
      · have h02:vert i≠vert j:=fun h =>
         (by omega:i≠j) (hvert_inj i j hi_lt hj_lt h)
        have h23:G.Adj (vert j) (vert (i+1)):=by
         have hmod:(i+2)%s=j:=by rw [Nat.mod_eq_of_lt (by omega:i+2<s),h2]
         have hadj:G.Adj (vert (i+1)) (vert j):=by simpa [hmod] using hnext (i+1) (by omega)
         exact hadj.symm
        have h30:G.Adj (vert (i+1)) (vert i):=by
         have:(i+1)%s=i+1:=Nat.mod_eq_of_lt (by omega)
         simpa [this] using (hnext i hi_lt).symm
        exact h4 (e4 hsi.2.1 hsj1.symm h23 h30
         h02 (hsi.1 (i+1) (by omega)))
      · by_cases hs1:j-i=s-1
        · have hiz:i=0/\j=s-1:=by omega
          rcases hiz with ⟨hi0,hj0⟩
          have h02:vert (s-1)≠vert 1:=fun h =>
           (by omega:s-1≠1) (hvert_inj (s-1) 1 (by omega) (by omega) h)
          have h01:G.Adj (vert (s-1)) (vert 0):=by
           have hmod:(s-1+1)%s=0:=by
            have:s-1+1=s:=by omega
            rw [this,Nat.mod_self]
           simpa [hmod] using hnext (s-1) (by omega)
          have h12:G.Adj (vert 0) (vert 1):=by
           have:(0+1)%s=1:=Nat.mod_eq_of_lt (by omega:1<s)
           simpa [this] using hnext 0 (by omega)
          have h23:G.Adj (vert 1) (apex i):=by
           have:(i+1)%s=1:=by rw [hi0,Nat.mod_eq_of_lt (by omega:1<s)]
           simpa [this] using hsi.2.2.symm
          have h30:G.Adj (apex i) (vert (s-1)):=by simpa [hj0] using hsj1.symm
          have h13:vert 0≠apex i:=by simpa [hi0] using (hsi.1 0 (by omega)).symm
          exact h4 (e4 h01 h12 h23 h30 h02 h13)
        · by_cases hs2:j-i=s-2
          · have hj2mod:(j+2)%s=i:=by
             have:j+2=i+s:=by omega
             rw [this,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,
              Nat.mod_eq_of_lt hi_lt]
            have hmid:((j+1)%s+1)%s=i:=by
             have hshift:(j+2)%s=((j+1)%s+1)%s:=by
              calc
               (j+2)%s=(j+1+1)%s:=rfl
               _=((j+1)%s+1%s)%s:=Nat.add_mod (j+1) 1 s
               _=((j+1)%s+1)%s:=by rw [Nat.mod_eq_of_lt (by omega:1<s)]
             rw [<- hshift,hj2mod]
            let mid:=(j+1)%s
            have h02:vert j≠vert i:=fun h =>
             (by omega:j≠i) (hvert_inj j i hj_lt hi_lt h)
            have h23:G.Adj (vert i) (vert mid):=by
             have hadj:=hnext mid (Nat.mod_lt _ (by omega))
             simpa [mid,hmid] using hadj.symm
            exact h4 (e4 hsj1 hsi.2.1.symm h23
             (hnext j hj_lt).symm h02 (hsi.1 mid (Nat.mod_lt _ (by omega))))
          · have hbounds:3<=j-i/\j-i<=s-3:=by
             omega
            obtain ⟨q,hq,hqlen,hqget⟩:=isPath_on_cycle c hc
             (by omega:i+1<=j) (by rw [hlen_c]; omega)
            have hfresh:apex i∉q.support:=by
             intro hmem
             obtain ⟨n,hn,hle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
             have hidx:i+1+n<s:=by
              rw [hqlen] at hle
              omega
             have hget:=hqget hle
             exact hsi.1 (i+1+n) hidx (by
              calc
               apex i=q.getVert n:=hn.symm
               _=c.getVert (i+1+n):=hget
               _=vert (i+1+n):=(hvert_lt _ hidx).symm)
            have hvz:G.Adj (c.getVert j) (apex i):=by
             rw [<- hvert_lt j hj_lt]
             exact hsj1
            have hzu:G.Adj (apex i) (c.getVert (i+1)):=by
             have heqi:(i+1)%s=i+1:=Nat.mod_eq_of_lt (by omega)
             simpa [heqi,hvert_lt (i+1) (by omega)] using hsi.2.2
            have hcyc:=isCycle_of_path_apex q hq (by rw [hqlen]; omega) hvz hzu hfresh
            have hlenp :
              (q.append (Walk.cons hvz (Walk.cons hzu Walk.nil))).length=j-i+1:=by
             rw [Walk.length_append,Walk.length_cons,Walk.length_cons,
              Walk.length_nil,hqlen]
             omega
            by_cases hlen4:j-i+1=4
            · exact hforbid _ hcyc (Or.inl (by rw [hlenp]; exact hlen4))
            · exact hforbid _ hcyc (Or.inr ⟨by rw [hlenp]; omega,by rw [hlenp]; omega⟩)
   have hapex_inj:∀ i j,i∈U->j∈U->apex i=apex j->i=j:=by
    intro i j hi hj heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt|hgt
    · exact hconflict i j hi hj hlt heq
    · exact hconflict j i hj hi hgt heq.symm
   let start:=(r+1)%s
   have hstart_lt:start < s:=Nat.mod_lt _ (by omega)
   have hmod_inj:∀ a b,a<=s-1->b<=s-1 ->
     (start+a)%s=(start+b)%s->a=b:=by
    intro a b ha hb heq
    have hcong:start+a ≡ start+b [MOD s]:=heq
    have hab:a ≡ b [MOD s]:=Nat.ModEq.add_left_cancel' start hcong
    change a%s=b%s at hab
    rw [Nat.mod_eq_of_lt (by omega:a<s),Nat.mod_eq_of_lt (by omega:b<s)] at hab
    exact hab
   have hmiss:(start+(s-1))%s=r:=by
    by_cases hr1:r+1<s
    · have hstart:start=r+1:=by
       show (r+1)%s=r+1
       exact Nat.mod_eq_of_lt hr1
      have hsum:r+1+(s-1)=r+s:=by omega
      calc
       (start+(s-1))%s=(r+1+(s-1))%s:=by rw [hstart]
       _=(r+s)%s:=by rw [hsum]
       _=r%s:=by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
       _=r:=Nat.mod_eq_of_lt hrlt
    · have hrs:r+1=s:=by omega
      have hstart:start=0:=by
       show (r+1)%s=0
       rw [hrs,Nat.mod_self]
      rw [hstart,Nat.zero_add,Nat.mod_eq_of_lt (by omega:s-1<s)]
      omega
   have hstep_mod:∀ i,((start+i)%s+1)%s=(start+(i+1))%s:=by
    intro i
    calc
     ((start+i)%s+1)%s
      = ((start+i)%s+1%s)%s:=by rw [Nat.mod_eq_of_lt (by omega:1<s)]
     _=(start+i+1)%s:=by rw [<- Nat.add_mod]
     _=(start+(i+1))%s:=rfl
   let vertP:ℕ->V:=fun i=>vert ((start+i)%s)
   let expand:ℕ->Bool:=fun i=>decide ((start+i)%s∈U)
   let apexP:ℕ->V:=fun i=>apex ((start+i)%s)
   have hval:∀ e,e < s->(start+(e+s-start)%s)%s=e:=by
    intro e he
    have hsum:start+(e+s-start)=e+s:=by omega
    have hleft:(start+(e+s-start)%s)%s =
      (start%s+(e+s-start)%s)%s:=by
     simp only [Nat.add_mod,Nat.mod_mod]
    have hright:(start+(e+s-start))%s =
      (start%s+(e+s-start)%s)%s:=Nat.add_mod _ _ _
    calc
     (start+(e+s-start)%s)%s=(start+(e+s-start))%s:=by rw [hleft,<- hright]
     _=(e+s)%s:=by rw [hsum]
     _=e:=by
      simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
      exact Nat.mod_eq_of_lt he
   let sel:Finset ℕ :=
    (Finset.range (s-1)).filter (fun i=>(start+i)%s∈U)
   have hsel_card:sel.card=U.card:=by
    refine Finset.card_bij (fun i _=>(start+i)%s) ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      exact hmod_inj i j
       (by have:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)
       (by have:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega) heq
    · intro e he
      have he_lt:e<s:=Finset.mem_range.mp (Finset.mem_filter.mp (hUsub he)).1
      have he_ne:e≠r:=fun h=>hrU (h▸he)
      have hi0:(e+s-start)%s<s-1:=by
       have hlt:(e+s-start)%s<s:=Nat.mod_lt _ (by omega)
       have hne:(e+s-start)%s≠s-1:=by
        intro h
        have:(start+(e+s-start)%s)%s=(start+(s-1))%s:=by rw [h]
        rw [hval e he_lt,hmiss] at this
        exact he_ne this
       omega
      refine ⟨(e+s-start)%s,?_,hval e he_lt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0,by rw [hval e he_lt]; exact he⟩
   have hfilter:((List.range (s-1)).filter expand).length=U.card:=by
    have hlist:(List.range (s-1)).filter expand =
      (List.range (s-1)).filter (fun i=>decide (i∈sel)):=by
     refine List.filter_congr ?_
     intro i hi
     have hi':i<s-1:=by simpa using hi
     simp only [expand]
     apply decide_eq_decide.mpr
     constructor
     · intro h
       exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi',h⟩
     · intro h
       exact (Finset.mem_filter.mp h).2
    rw [hlist]
    have hbound:∀ i∈sel,i<s-1:=fun i hi =>
     Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [range_filter_mem_card sel (s-1) hbound,hsel_card]
   have hedge:∀ i,i < s-1->G.Adj (vertP i) (vertP (i+1)):=by
    intro i hi
    have hadj:=hnext ((start+i)%s) (Nat.mod_lt _ (by omega))
    simpa [vertP,hstep_mod i] using hadj
   have hapex1:∀ i,i < s-1->expand i=true->G.Adj (vertP i) (apexP i):=by
    intro i hi hexp
    have he:(start+i)%s∈U:=by simpa [expand] using hexp
    simpa [vertP,apexP] using (hapex_spec _ he).2.1
   have hapex2:∀ i,i < s-1->expand i=true->G.Adj (apexP i) (vertP (i+1)):=by
    intro i hi hexp
    have he:(start+i)%s∈U:=by simpa [expand] using hexp
    simpa [apexP,vertP,hstep_mod i] using (hapex_spec _ he).2.2
   have hvertP:∀ i j,i<=s-1->j<=s-1->vertP i=vertP j->i=j:=by
    intro i j hi hj heq
    apply hmod_inj i j hi hj
    exact hvert_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
     (by simpa [vertP] using heq)
   have hfresh:∀ i j,i < s-1->expand i=true->j<=s-1->apexP i≠vertP j:=by
    intro i j hi hexp hj
    have he:(start+i)%s∈U:=by simpa [expand] using hexp
    simpa [apexP,vertP] using
     (hapex_spec _ he).1 ((start+j)%s) (Nat.mod_lt _ (by omega))
   have hinjP:∀ i j,i < s-1->j < s-1->expand i=true->expand j=true ->
     apexP i=apexP j->i=j:=by
    intro i j hi hj hexi hexj heq
    have he1:(start+i)%s∈U:=by simpa [expand] using hexi
    have he2:(start+j)%s∈U:=by simpa [expand] using hexj
    exact hmod_inj i j (by omega) (by omega)
     (hapex_inj _ _ he1 he2 (by simpa [apexP] using heq))
   obtain ⟨lst,hne,hhead,hlast,hchain,hnodup,hlen,_⟩ :=
    exists_selective_prefix vertP apexP expand (s-1) hedge hapex1 hapex2 hvertP hfresh hinjP
   let w0:=Walk.ofSupport lst hne hchain
   have hwpath:w0.IsPath:=by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    exact hnodup
   have hlenw:w0.length=2^k-1:=by
    have hlenp:lst.length=2^k:=by
     rw [hlen,hfilter,hUcard]
     have hsle:s<=2^k:=by simpa [hlen_c] using hle
     omega
    rw [Walk.length_ofSupport,hlenp]
   have hclose:G.Adj (lst.getLast hne) (lst.head hne):=by
    rw [hlast,hhead]
    have hlastv:vertP (s-1)=vert r:=by simp [vertP,hmiss]
    have hheadv:vertP 0=vert start:=by simp [vertP,Nat.zero_add,Nat.mod_eq_of_lt hstart_lt]
    rw [hlastv,hheadv]
    simpa [show start=(r+1)%s from rfl] using hnext r hrlt
   have hlong:1<w0.length:=by
    rw [hlenw]
    have h4k:4<=2^k:=by simpa using (Nat.pow_le_pow_right (by decide:0<2) hk)
    omega
   have hcyc:=isCycle_of_path_edge w0 hwpath hclose hlong
   exact ⟨k,lst.head hne,w0.append (Walk.cons hclose Walk.nil),hk,hcyc,by
    rw [Walk.length_append,Walk.length_cons,Walk.length_nil,hlenw]
    have hpos:1<=2^k:=by omega
    exact Nat.sub_add_cancel (le_trans (by omega:1<=4) (by
     simpa using (Nat.pow_le_pow_right (by decide:0<2) hk)))⟩
theorem privA
  {V:Type} {G:SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {w0:V} (c:G.Walk w0 w0) (hc:c.IsCycle) (k:ℕ)
  (hk:2<=k) (hle:c.length<=2^k) (hroom:2^k < 2*c.length)
  (U:Finset ℕ) (z:ℕ->V) (hcard:U.card=2^k-c.length)
  (hU:∀ i∈U,i < c.length)
  (hzinj:∀ i∈U,∀ j∈U,z i=z j->i=j)
  (hz:∀ i∈U,(∀ n,n<=c.length->z i≠c.getVert n) /\
   G.Adj (c.getVert i) (z i)/\G.Adj (z i) (c.getVert ((i+1)%c.length))) :
  ∃ (k:ℕ) (v:V) (p:G.Walk v v),2<=k/\p.IsCycle/\p.length=2^k:=by
 classical
 let s:=c.length
 have hlen_c:c.length=s:=rfl
 by_cases hpow:s=2^k
 · exact ⟨k,w0,c,hk,hc,hpow⟩
 · let vert:ℕ->V:=fun i=>c.getVert (i%s)
   have hvert_lt:∀ i,i < s->vert i=c.getVert i:=by
    intro i hi
    simp [vert,Nat.mod_eq_of_lt hi]
   have hvert_inj:∀ i j,i < s->j < s->vert i=vert j->i=j:=by
    intro i j hi hj heq
    have heq':c.getVert i=c.getVert j:=by rw [<- hvert_lt i hi,<- hvert_lt j hj,heq]
    have:=hc.getVert_injOn'
     (by rw [Set.mem_ofPred]; omega)
     (by rw [Set.mem_ofPred]; omega) heq'
    omega
   have hnext:∀ i,i < s->G.Adj (vert i) (vert ((i+1)%s)):=by
    intro i hi
    have hadj:=c.adj_getVert_succ (by rw [hlen_c]; omega:i<c.length)
    by_cases hlast:i+1<s
    · have hmod:(i+1)%s=i+1:=Nat.mod_eq_of_lt hlast
      rw [hmod,hvert_lt i hi,hvert_lt (i+1) hlast]
      exact hadj
    · have his:i+1=s:=by omega
      have hmod:(i+1)%s=0:=by rw [his,Nat.mod_self]
      have hget:c.getVert (i+1)=c.getVert 0:=by rw [his,<- hlen_c,Walk.getVert_length,Walk.getVert_zero]
      rw [hvert_lt i hi,hmod,hvert_lt 0 (by have:=hc.three_le_length; omega),<- hget]
      exact hadj
   have hapex_spec (i:ℕ) (hi:i∈U) :
     (∀ t,t < s->z i≠vert t)/\G.Adj (vert i) (z i) /\
      G.Adj (z i) (vert ((i+1)%s)):=by
    obtain ⟨hoff,hadj1,hadj2⟩:=hz i hi
    refine ⟨?_,?_,?_⟩
    · intro t ht heq
      exact hoff t (by omega) (by simpa [vert,Nat.mod_eq_of_lt ht] using heq)
    · have hlt:i<s:=by simpa [hlen_c] using hU i hi
      simpa [vert,Nat.mod_eq_of_lt hlt] using hadj1
    · simpa [vert,Nat.mod_mod] using hadj2
   have hUlt:U.card<(Finset.range s).card:=by
    rw [hcard,Finset.card_range,hlen_c]
    omega
   obtain ⟨r,hr,hrU⟩:=Finset.exists_mem_notMem_of_card_lt_card hUlt
   have hrlt:r<s:=Finset.mem_range.mp hr
   let start:=(r+1)%s
   have hstart_lt:start < s:=Nat.mod_lt _ (by omega)
   have hmod_inj:∀ a b,a<=s-1->b<=s-1 ->
     (start+a)%s=(start+b)%s->a=b:=by
    intro a b ha hb heq
    have hcong:start+a ≡ start+b [MOD s]:=heq
    have hab:a ≡ b [MOD s]:=Nat.ModEq.add_left_cancel' start hcong
    change a%s=b%s at hab
    rw [Nat.mod_eq_of_lt (by omega:a<s),Nat.mod_eq_of_lt (by omega:b<s)] at hab
    exact hab
   have hmiss:(start+(s-1))%s=r:=by
    by_cases hr1:r+1<s
    · have hstart:start=r+1:=by
       show (r+1)%s=r+1
       exact Nat.mod_eq_of_lt hr1
      have hsum:r+1+(s-1)=r+s:=by omega
      calc
       (start+(s-1))%s=(r+1+(s-1))%s:=by rw [hstart]
       _=(r+s)%s:=by rw [hsum]
       _=r%s:=by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
       _=r:=Nat.mod_eq_of_lt hrlt
    · have hrs:r+1=s:=by omega
      have hstart:start=0:=by
       show (r+1)%s=0
       rw [hrs,Nat.mod_self]
      rw [hstart,Nat.zero_add,Nat.mod_eq_of_lt (by omega:s-1<s)]
      omega
   have hstep_mod:∀ i,((start+i)%s+1)%s=(start+(i+1))%s:=by
    intro i
    calc
     ((start+i)%s+1)%s
      = ((start+i)%s+1%s)%s:=by rw [Nat.mod_eq_of_lt (by omega:1<s)]
     _=(start+i+1)%s:=by rw [<- Nat.add_mod]
     _=(start+(i+1))%s:=rfl
   let vertP:ℕ->V:=fun i=>vert ((start+i)%s)
   let expand:ℕ->Bool:=fun i=>decide ((start+i)%s∈U)
   let apexP:ℕ->V:=fun i=>z ((start+i)%s)
   have hval:∀ e,e < s->(start+(e+s-start)%s)%s=e:=by
    intro e he
    have hsum:start+(e+s-start)=e+s:=by omega
    have hleft:(start+(e+s-start)%s)%s =
      (start%s+(e+s-start)%s)%s:=by
     simp only [Nat.add_mod,Nat.mod_mod]
    have hright:(start+(e+s-start))%s =
      (start%s+(e+s-start)%s)%s:=Nat.add_mod _ _ _
    calc
     (start+(e+s-start)%s)%s=(start+(e+s-start))%s:=by rw [hleft,<- hright]
     _=(e+s)%s:=by rw [hsum]
     _=e:=by
      simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
      exact Nat.mod_eq_of_lt he
   let sel:Finset ℕ :=
    (Finset.range (s-1)).filter (fun i=>(start+i)%s∈U)
   have hsel_card:sel.card=U.card:=by
    refine Finset.card_bij (fun i _=>(start+i)%s) ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      exact hmod_inj i j
       (by have:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)
       (by have:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega) heq
    · intro e he
      have he_lt:e<s:=hU e he
      have he_ne:e≠r:=fun h=>hrU (h▸he)
      have hi0:(e+s-start)%s<s-1:=by
       have hlt:(e+s-start)%s<s:=Nat.mod_lt _ (by omega)
       have hne:(e+s-start)%s≠s-1:=by
        intro h
        have:(start+(e+s-start)%s)%s=(start+(s-1))%s:=by rw [h]
        rw [hval e he_lt,hmiss] at this
        exact he_ne this
       omega
      refine ⟨(e+s-start)%s,?_,hval e he_lt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0,by rw [hval e he_lt]; exact he⟩
   have hfilter:((List.range (s-1)).filter expand).length=U.card:=by
    have hlist:(List.range (s-1)).filter expand =
      (List.range (s-1)).filter (fun i=>decide (i∈sel)):=by
     refine List.filter_congr ?_
     intro i hi
     have hi':i<s-1:=by simpa using hi
     simp only [expand]
     apply decide_eq_decide.mpr
     constructor
     · intro h
       exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi',h⟩
     · intro h
       exact (Finset.mem_filter.mp h).2
    rw [hlist]
    have hbound:∀ i∈sel,i<s-1:=fun i hi =>
     Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [range_filter_mem_card sel (s-1) hbound,hsel_card]
   have hedge:∀ i,i < s-1->G.Adj (vertP i) (vertP (i+1)):=by
    intro i hi
    have hadj:=hnext ((start+i)%s) (Nat.mod_lt _ (by omega))
    simpa [vertP,hstep_mod i] using hadj
   have hapex1:∀ i,i < s-1->expand i=true->G.Adj (vertP i) (apexP i):=by
    intro i hi hexp
    have he:(start+i)%s∈U:=by simpa [expand] using hexp
    simpa [vertP,apexP] using (hapex_spec _ he).2.1
   have hapex2:∀ i,i < s-1->expand i=true->G.Adj (apexP i) (vertP (i+1)):=by
    intro i hi hexp
    have he:(start+i)%s∈U:=by simpa [expand] using hexp
    simpa [apexP,vertP,hstep_mod i] using (hapex_spec _ he).2.2
   have hvertP:∀ i j,i<=s-1->j<=s-1->vertP i=vertP j->i=j:=by
    intro i j hi hj heq
    apply hmod_inj i j hi hj
    exact hvert_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
     (by simpa [vertP] using heq)
   have hfresh:∀ i j,i < s-1->expand i=true->j<=s-1->apexP i≠vertP j:=by
    intro i j hi hexp hj
    have he:(start+i)%s∈U:=by simpa [expand] using hexp
    simpa [apexP,vertP] using
     (hapex_spec _ he).1 ((start+j)%s) (Nat.mod_lt _ (by omega))
   have hinjP:∀ i j,i < s-1->j < s-1->expand i=true->expand j=true ->
     apexP i=apexP j->i=j:=by
    intro i j hi hj hexi hexj heq
    have he1:(start+i)%s∈U:=by simpa [expand] using hexi
    have he2:(start+j)%s∈U:=by simpa [expand] using hexj
    exact hmod_inj i j (by omega) (by omega)
     (hzinj _ he1 _ he2 (by simpa [apexP] using heq))
   obtain ⟨lst,hne,hhead,hlast,hchain,hnodup,hlen,_⟩ :=
    exists_selective_prefix vertP apexP expand (s-1) hedge hapex1 hapex2 hvertP hfresh hinjP
   let wpath:=Walk.ofSupport lst hne hchain
   have hwpath:wpath.IsPath:=by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    exact hnodup
   have hlenw:wpath.length=2^k-1:=by
    have hlenp:lst.length=2^k:=by
     rw [hlen,hfilter,hcard]
     have hsle:s<=2^k:=by simpa [hlen_c] using hle
     omega
    rw [Walk.length_ofSupport,hlenp]
   have hclose:G.Adj (lst.getLast hne) (lst.head hne):=by
    rw [hlast,hhead]
    have hlastv:vertP (s-1)=vert r:=by simp [vertP,hmiss]
    have hheadv:vertP 0=vert start:=by simp [vertP,Nat.zero_add,Nat.mod_eq_of_lt hstart_lt]
    rw [hlastv,hheadv]
    simpa [show start=(r+1)%s from rfl] using hnext r hrlt
   have hlong:1<wpath.length:=by
    rw [hlenw]
    have h4k:4<=2^k:=by simpa using (Nat.pow_le_pow_right (by decide:0<2) hk)
    omega
   have hcyc:=isCycle_of_path_edge wpath hwpath hclose hlong
   exact ⟨k,lst.head hne,wpath.append (Walk.cons hclose Walk.nil),hk,hcyc,by
    rw [Walk.length_append,Walk.length_cons,Walk.length_nil,hlenw]
    exact Nat.sub_add_cancel (le_trans (by omega:1<=4) (by
     simpa using (Nat.pow_le_pow_right (by decide:0<2) hk)))⟩
theorem wedge4
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {v:V}
  (hfork:((nbh G v).filter
    (fun a=>2<=((nbh G v).filter (fun b=>G.Adj a b)).card)).card > 0) :
  ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4:=by
 let N:=nbh G v
 let A:=N.filter (fun a=>2<=(N.filter (fun b=>G.Adj a b)).card)
 have hpos:0<A.card:=by simpa [A,N] using hfork
 obtain ⟨a,ha⟩:=Finset.card_pos.mp hpos
 have haN:a∈N:=(Finset.mem_filter.mp ha).1
 let B:=N.filter (fun b=>G.Adj a b)
 have hB:2<=B.card:=by simpa [B] using (Finset.mem_filter.mp ha).2
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (by omega:0<B.card)
 obtain ⟨c,hc,hbc⟩:=Finset.exists_mem_ne (by omega:1<B.card) b
 have hbA:G.Adj a b:=(Finset.mem_filter.mp hb).2
 have hcA:G.Adj a c:=(Finset.mem_filter.mp hc).2
 have hvb:G.Adj v b:=(mNb G v b).mp (Finset.mem_filter.mp hb).1
 have hvc:G.Adj v c:=(mNb G v c).mp (Finset.mem_filter.mp hc).1
 have hva:G.Adj v a:=(mNb G v a).mp haN
 exact e4 hbA.symm hcA hvc.symm hvb hbc.symm hva.ne.symm
theorem oneEar
  {V:Type} {G:SimpleGraph V} [DecidableRel G.Adj]
  {w0:V} (c:G.Walk w0 w0) (hc:c.IsCycle) (k i:ℕ)
  (hk:2<=k) (hi:i<c.length)
  (q:G.Walk (c.getVert i) w0) (hq:q.IsPath)
  (hlen:i+q.length=2^k)
  (hproper:2^k < c.length\/1 < q.length)
  (hoff:∀ n,0 < n->n < q.length->q.getVert n∉c.support) :
  ∃ (k:ℕ) (v:V) (w:G.Walk v v),2<=k/\w.IsCycle/\w.length=2^k:=by
 have hshortcut:q.length<c.length-i\/1<q.length:=by
  rcases hproper with hlt|hq1
  · left
    have hsum:i+q.length<c.length:=by simpa [hlen] using hlt
    omega
  · right
    exact hq1
 have hs3:3<=c.length:=hc.three_le_length
 have h4:4<=2^k:=by
  calc
   (4:ℕ)=2^2:=by decide
   _<=2^k:=Nat.pow_le_pow_right (by decide:0<2) hk
 have hi_pos:0< i:=by
  by_contra hi0
  have hi0:i=0:=by omega
  have hstart:c.getVert i=w0:=by rw [hi0,Walk.getVert_zero]
  have hclosed:q.getVert q.length=c.getVert i:=by rw [Walk.getVert_length,hstart]
  have hq0:q.length=0 :=
   (hq.getVert_eq_start_iff (le_rfl:q.length<=q.length)).mp hclosed
  omega
 have hq_pos:0<q.length:=by
  by_contra hq0
  have hq0:q.length=0:=by omega
  have hsame:c.getVert i=w0:=(Walk.exists_length_eq_zero_iff).mp ⟨q,hq0⟩
  have hi0:i=0\/i=c.length :=
   (hc.getVert_endpoint_iff (by omega:i<=c.length)).mp hsame
  omega
 obtain ⟨path,hpath,hplen,hget⟩ :=
  isPath_on_cycle c hc (i:=0) (j:=i) (by omega) (by omega)
 have hheadp:w0∉path.support.tail:=by
  have hcons:=List.cons_head_tail path.support_ne_nil
  rw [path.head_support] at hcons
  have hnodup:=hpath.support_nodup
  rw [<- hcons,List.nodup_cons] at hnodup
  simpa [Walk.getVert_zero] using hnodup.1
 have hheadq:c.getVert i∉q.support.tail:=by
  have hcons:=List.cons_head_tail q.support_ne_nil
  rw [q.head_support] at hcons
  have hnodup:=hq.support_nodup
  rw [<- hcons,List.nodup_cons] at hnodup
  exact hnodup.1
 have hdis:path.support.tail.Disjoint q.support.tail:=by
  intro x hxp hxq
  obtain ⟨n,hn,hnle⟩ :=
   (Walk.mem_support_iff_exists_getVert).mp (List.mem_of_mem_tail hxq)
  have hn_pos:0<n:=by
   by_contra hn0
   have hn0:n=0:=by omega
   have hx0:x=c.getVert i:=by rw [<- hn,hn0,Walk.getVert_zero]
   exact hheadq (hx0▸hxq)
  by_cases hlast:n=q.length
  · have hxw:x=w0:=by rw [<- hn,hlast,Walk.getVert_length]
    exact hheadp (hxw▸hxp)
  · have hmid:n<q.length:=by omega
    have hfresh:q.getVert n∉c.support:=hoff n hn_pos hmid
    obtain ⟨t,ht,htle⟩ :=
     (Walk.mem_support_iff_exists_getVert).mp (List.mem_of_mem_tail hxp)
    have htget:path.getVert t=c.getVert t:=by simpa using hget htle
    have hxin:x∈c.support :=
     (Walk.mem_support_iff_exists_getVert).mpr ⟨t,by rw [<- htget,ht],by
      rw [hplen] at htle
      omega⟩
    exact hfresh (hn▸hxin)
 have hlong:1<path.length\/1<q.length:=by
  rw [hplen]
  rcases hshortcut with hcut|hq1
  · by_contra hshort
    simp only [not_or,not_lt] at hshort
    have:q.length<c.length-i:=hcut
    omega
  · exact Or.inr hq1
 have h0:c.getVert 0=w0:=Walk.getVert_zero c
 have hpath0:(path.copy h0 rfl).IsPath:=by
  rw [Walk.isPath_def,Walk.support_copy]
  rwa [<- Walk.isPath_def]
 have hdis0:(path.copy h0 rfl).support.tail.Disjoint q.support.tail:=by
  rw [Walk.support_copy]
  exact hdis
 have hcycle:=hpath0.isCycle_append hq hdis0 (by rwa [Walk.length_copy])
 have htot:((path.copy h0 rfl).append q).length=2^k:=by rw [Walk.length_append,Walk.length_copy,hplen,Nat.sub_zero,hlen]
 exact ⟨k,w0,(path.copy h0 rfl).append q,hk,hcycle,htot⟩
theorem pigeon4
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {v:V}
  (hmany :
   ((nbh G v ×ˢ Finset.univ).filter (fun p=>G.Adj p.1 p.2)).card -
    ((nbh G v ×ˢ nbh G v).filter
     (fun p=>G.Adj p.1 p.2)).card >
   Fintype.card V-1) :
  ∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=4:=by
 classical
 haveI:DecidableEq V:=Classical.typeDecidableEq V
 let N:=nbh G v
 let All:=(N ×ˢ Finset.univ).filter (fun p=>G.Adj p.1 p.2)
 let Internal:=(N ×ˢ N).filter (fun p=>G.Adj p.1 p.2)
 let ToV:=All.filter (fun p=>p.2=v)
 let E:=All.filter (fun p=>¬ (p.2=v\/G.Adj v p.2))
 have hAll:All.card =
   ((nbh G v ×ˢ Finset.univ).filter (fun p=>G.Adj p.1 p.2)).card:=rfl
 have hInt:Internal.card =
   ((nbh G v ×ˢ nbh G v).filter
    (fun p=>G.Adj p.1 p.2)).card:=rfl
 have hN:N.card=G.degree v:=by simp [N,card_neighborFinset_eq_degree]
 have hsplit:=Finset.card_filter_add_card_filter_not
  (s:=All) (fun p=>p.2=v\/G.Adj v p.2)
 have hEsplit:E.card+(All.filter (fun p=>p.2=v\/G.Adj v p.2)).card=All.card:=by simpa [E,add_comm] using hsplit
 have hto:ToV.card=N.card:=by
  rw [<- Finset.card_image_of_injective (s:=N) (f:=fun u=>(u,v))
   (fun u₁ u₂ h=>congrArg Prod.fst h)]
  congr 1
  ext p
  constructor
  · intro hp
    have hT:=Finset.mem_filter.mp hp
    have hA:=Finset.mem_filter.mp hT.1
    have hprod:=Finset.mem_product.mp hA.1
    exact Finset.mem_image.mpr ⟨p.1,hprod.1,Prod.ext rfl hT.2.symm⟩
  · intro hp
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
    have hadj:G.Adj u v:=((mNb G v u).mp hu).symm
    exact Finset.mem_filter.mpr ⟨
     Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,hadj⟩,
     rfl⟩
 have hP:All.filter (fun p=>p.2=v\/G.Adj v p.2)=Internal ∪ ToV:=by
  ext p
  constructor
  · intro hp
    have hF:=Finset.mem_filter.mp hp
    have hA:=Finset.mem_filter.mp hF.1
    have hprod:=Finset.mem_product.mp hA.1
    rcases hF.2 with h2|hv
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hF.1,h2⟩))
    · have hp2:p.2∈N:=(mNb G v p.2).mpr hv
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
       ⟨Finset.mem_product.mpr ⟨hprod.1,hp2⟩,hA.2⟩))
  · intro hp
    rw [Finset.mem_union] at hp
    rcases hp with hp|hp
    · have hI:=Finset.mem_filter.mp hp
      have hprod:=Finset.mem_product.mp hI.1
      have hv:G.Adj v p.2:=(mNb G v p.2).mp hprod.2
      have hpAll:p∈All:=Finset.mem_filter.mpr
       ⟨Finset.mem_product.mpr ⟨hprod.1,Finset.mem_univ _⟩,hI.2⟩
      exact Finset.mem_filter.mpr ⟨hpAll,Or.inr hv⟩
    · have hT:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hT.1,Or.inl hT.2⟩
 have hdis:Disjoint Internal ToV:=by
  rw [Finset.disjoint_left]
  intro p hp hto'
  have hI:=Finset.mem_filter.mp hp
  have hT:=Finset.mem_filter.mp hto'
  have hvN:v∈N:=by simpa [hT.2] using (Finset.mem_product.mp hI.1).2
  exact (Finset.disjoint_left.mp (G.neighborFinset_disjoint_singleton v)) hvN
   (Finset.mem_singleton_self v)
 have hPcard:(All.filter (fun p=>p.2=v\/G.Adj v p.2)).card
   = Internal.card+N.card:=by
  rw [hP,Finset.card_union_of_disjoint hdis,hto]
 have hsum:All.card=E.card+Internal.card+N.card:=by omega
 have hdeg_le:N.card+1<=Fintype.card V:=by
  rw [<- Finset.card_singleton v,
   <- Finset.card_union_of_disjoint (G.neighborFinset_disjoint_singleton v)]
  exact Finset.card_le_card (Finset.subset_univ _)
 have hElt:Fintype.card V-1-N.card<E.card:=by
  rw [hAll,hInt,hN] at hsum
  omega
 let Outside:=(Finset.univ.filter (fun w:V=>¬ G.Adj v w)).erase v
 have hvmem:v∈Finset.univ.filter (fun w:V=>¬ G.Adj v w):=by simp
 have hnot:(Finset.univ.filter (fun w:V=>¬ G.Adj v w)).card
   = Fintype.card V-N.card:=by
  have hsplitN:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (G.Adj v)
  have hNv:(Finset.univ.filter (G.Adj v)).card=N.card:=by
   congr 1
   ext w
   simp [N,mNb]
  rw [Finset.card_univ,hNv] at hsplitN
  omega
 have hcard_out:Outside.card=Fintype.card V-1-N.card:=by
  rw [Finset.card_erase_of_mem hvmem,hnot]
  omega
 have hlt:Outside.card<E.card:=by
  rw [hcard_out]
  exact hElt
 have hmap:Set.MapsTo Prod.snd (E:Set (V × V)) (Outside:Set V):=by
  intro p hp
  have hpE:=Finset.mem_filter.mp hp
  have hpA:=Finset.mem_filter.mp hpE.1
  refine Finset.mem_erase.mpr ⟨?_,?_⟩
  · intro h
    exact hpE.2 (Or.inl h)
  · simp
    exact fun h=>hpE.2 (Or.inr h)
 obtain ⟨p,hp,q,hq,hpq,hsame⟩ :=
  Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
 have hpE:=Finset.mem_filter.mp hp
 have hqE:=Finset.mem_filter.mp hq
 have hpA:=Finset.mem_filter.mp hpE.1
 have hqA:=Finset.mem_filter.mp hqE.1
 have hne:p.1≠q.1:=by
  intro h
  exact hpq (Prod.ext h hsame)
 have hvb:G.Adj v p.1 :=
  (mNb G v p.1).mp (Finset.mem_product.mp hpA.1).1
 have hvd:G.Adj v q.1 :=
  (mNb G v q.1).mp (Finset.mem_product.mp hqA.1).1
 have hwq:G.Adj q.1 p.2:=by
  rw [hsame]
  exact hqA.2
 have hwn:p.2≠v:=by
  intro h
  exact hpE.2 (Or.inl h)
 exact e4 hpA.2 hwq.symm hvd.symm hvb hne hwn
private lemma false_of_path_back_long
  {V:Type} {G:SimpleGraph V} {a b:V} (w:G.Walk a b) (hw:w.IsPath)
  (hback:G.Adj b a) (hge:7<=w.length)
  (hshort:∀ (x:V) (c:G.Walk x x),c.IsCycle->c.length<=7):False:=by
 have hc:=isCycle_of_path_edge w hw hback (by omega)
 have hlen:(w.append (Walk.cons hback Walk.nil)).length=w.length+1:=by simp [Walk.length_append,Walk.length_cons,Walk.length_nil]
 have:=hshort _ _ hc
 omega
private lemma fewN
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {x a b:V} (hdeg:3<=G.degree x)
  (hsub:nbh G x⊆({a,b}:Finset V)):False:=by
 have hcard:3<=(nbh G x).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
 have hle:=Finset.card_le_card hsub
 have htwo:({a,b}:Finset V).card<=2:=by
  calc
   ({a,b}:Finset V).card<=({b}:Finset V).card+1:=Finset.card_insert_le _ _
   _=2:=by simp
 omega
theorem cyc7
  {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
  (hmin:3<=G.minDegree)
  (hshort:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=7) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 classical
 haveI:DecidableEq V:=Classical.typeDecidableEq V
 have hne:Nonempty V:=by
  by_contra hempty
  have:IsEmpty V:=not_nonempty_iff.mp hempty
  have:Subsingleton V:=⟨fun u=>isEmptyElim u⟩
  have:G.minDegree=0:=G.minDegree_of_subsingleton
  omega
 obtain ⟨u,v,p,hp,hmax⟩ :=
  Walk.exists_isPath_forall_isPath_length_le_length G
 have hon:∀ x,G.Adj u x->x∈p.support:=by
  intro x hx
  by_contra hnin
  have hq:(Walk.cons hx.symm p).IsPath:=hp.cons hnin (h:=hx.symm)
  have hlonger:p.length<(Walk.cons hx.symm p).length:=by simp
  exact (hmax x v _ hq).not_gt hlonger
 have hdeg_u:3<=G.degree u:=hmin.trans (G.minDegree_le_degree u)
 have hcard:3<=(nbh G u).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg_u
 obtain ⟨n1,hn1⟩:=Finset.card_pos.mp (by omega:0<(nbh G u).card)
 have hx1:G.Adj u n1:=(mNb G u n1).mp hn1
 let s:Finset ℕ :=
  (Finset.range (p.length+1)).filter fun n=>1<=n/\G.Adj u (p.getVert n)
 have hsne:s.Nonempty:=by
  have hxmem:n1∈p.support:=hon n1 hx1
  obtain ⟨n,hn,hle⟩:=(Walk.mem_support_iff_exists_getVert).mp hxmem
  have hn1le:1<=n:=by
   by_contra h0
   have hn0:n=0:=by omega
   apply hx1.ne
   simpa [hn0,Walk.getVert_zero] using hn
  refine ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn1le,?_⟩⟩
  simpa [hn] using hx1
 let b:ℕ:=s.max' hsne
 have hb_mem:b∈s:=s.max'_mem hsne
 have hb_le_len:b<=p.length:=by
  have:b<p.length+1:=Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
  omega
 have idx {x:V} (hx:G.Adj u x):∃ n,1<=n/\n<=b/\p.getVert n=x:=by
  have hxmem:x∈p.support:=hon x hx
  obtain ⟨n,hn,hle⟩:=(Walk.mem_support_iff_exists_getVert).mp hxmem
  have hn1le:1<=n:=by
   by_contra h0
   have hn0:n=0:=by omega
   apply hx.ne
   simpa [hn0,Walk.getVert_zero] using hn
  have hns:n∈s :=
   Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn1le,by simpa [hn] using hx⟩
  exact ⟨n,hn1le,s.le_max' n hns,hn⟩
 have hb_ge:3<=b:=by
  by_contra hlt
  have hb2:b<=2:=by omega
  have hsub:nbh G u⊆({p.getVert 1,p.getVert 2}:Finset V):=by
   intro t ht
   have htadj:G.Adj u t:=(mNb G u t).mp ht
   obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
   have hn2:n=1\/n=2:=by omega
   rcases hn2 with rfl|rfl
   · exact Finset.mem_insert.mpr (Or.inl hn.symm)
   · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
  exact fewN hdeg_u hsub
 have hback:G.Adj (p.getVert b) u:=by
  have hadj:G.Adj u (p.getVert b):=(Finset.mem_filter.mp hb_mem).2.2
  exact hadj.symm
 have htake:(p.take b).IsPath:=hp.take b
 have htake_len:(p.take b).length=b:=by simp [Walk.take_length,hb_le_len]
 have hcB:((p.take b).append (Walk.cons hback Walk.nil)).IsCycle :=
  isCycle_of_path_edge (p.take b) htake hback (by rw [htake_len]; omega)
 have hBlen:((p.take b).append (Walk.cons hback Walk.nil)).length=b+1:=by simp [Walk.length_append,Walk.length_cons,Walk.length_nil,htake_len]
 have hb_le:b<=6:=by
  have hle7:=hshort _ _ hcB
  omega
 have hlen3:3<=p.length:=by omega
 have hadj1:G.Adj u (p.getVert 1):=by simpa [Walk.getVert_zero] using p.adj_getVert_succ (i:=0) (by omega)
 have adjS {i:ℕ} (hi:i<p.length):G.Adj (p.getVert i) (p.getVert (i+1)) :=
  p.adj_getVert_succ (i:=i) hi
 have vert_ne {i j:ℕ} (hi:i<=p.length) (hj:j<=p.length) (hij:i≠j) :
   p.getVert i≠p.getVert j:=by
  intro h
  exact hij (hp.getVert_injOn hi hj h)
 have vert_ne_u {i:ℕ} (hi:i<=p.length) (h0:i≠0):p.getVert i≠u:=by
  intro h
  have heq:p.getVert i=p.getVert 0:=h.trans p.getVert_zero.symm
  exact h0 (hp.getVert_injOn hi (Nat.zero_le _) heq)
 have cyc4 {a b c d:V} (h1:G.Adj a b) (h2:G.Adj b c) (h3:G.Adj c d)
   (h4:G.Adj d a) (hac:a≠c) (hbd:b≠d) :
   ∃ (k:ℕ) (w:V) (c:G.Walk w w),2<=k/\c.IsCycle/\c.length=2^k:=by
  obtain ⟨w,c,hc,hlen⟩:=e4 h1 h2 h3 h4 hac hbd
  exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
 have not_drop {k t:ℕ} (hk:k<=p.length) (ht:t<k) :
   p.getVert t∉(p.drop k).support:=by
  intro hmem
  obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
  have hidx:p.getVert (k+m)=p.getVert t:=by simpa [Walk.drop_getVert] using hm
  have hmN:k+m<=p.length:=by
   rw [Walk.drop_length] at hmle
   omega
  exact absurd hidx (vert_ne (i:=k+m) (j:=t) hmN (by omega) (by omega))
 by_cases hdiff :
   ∃ i,i+2<=p.length/\G.Adj u (p.getVert i)/\G.Adj u (p.getVert (i+2))
 · obtain ⟨i,hi,hai,hai2⟩:=hdiff
   have e1:G.Adj (p.getVert i) (p.getVert (i+1)):=adjS (by omega)
   have e2:G.Adj (p.getVert (i+1)) (p.getVert ((i+1)+1)):=adjS (by omega)
   have e2':G.Adj (p.getVert (i+1)) (p.getVert (i+2)):=by simpa [show (i+1)+1=i+2 by omega] using e2
   exact cyc4 hai e1 e2' hai2.symm
    (vert_ne_u (i:=i+1) (by omega) (by omega)).symm
    (vert_ne (i:=i) (j:=i+2) (by omega) (by omega) (by omega))
 · have hno3:¬ G.Adj u (p.getVert 3):=by
    intro h
    have h3:G.Adj u (p.getVert (1+2)):=by simpa [show (1+2)=3 by decide] using h
    exact hdiff ⟨1,by omega,hadj1,h3⟩
   have hb5:5<=b:=by
    by_contra hlt
    have hb4:b=3\/b=4:=by omega
    rcases hb4 with hb3|hb4
    · exact hno3 (by simpa [hb3] using (Finset.mem_filter.mp hb_mem).2.2)
    · have hadj4:G.Adj u (p.getVert 4):=by
       simpa [hb4] using (Finset.mem_filter.mp hb_mem).2.2
      by_cases h2s:G.Adj u (p.getVert 2)
      · have h4':G.Adj u (p.getVert (2+2)):=by
         simpa [show (2+2)=4 by decide] using hadj4
        exact hdiff ⟨2,by omega,h2s,h4'⟩
      · have hsub:nbh G u⊆({p.getVert 1,p.getVert 4}:Finset V):=by
         intro t ht
         have htadj:G.Adj u t:=(mNb G u t).mp ht
         obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
         have hn4:n=1\/n=2\/n=3\/n=4:=by omega
         rcases hn4 with rfl|rfl|rfl|rfl
         · exact Finset.mem_insert.mpr (Or.inl hn.symm)
         · exact (h2s (hn.symm▸htadj)).elim
         · exact (hno3 (hn.symm▸htadj)).elim
         · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
        exact fewN hdeg_u hsub
   have hlen5:5<=p.length:=by omega
   by_cases h2:G.Adj u (p.getVert 2)
   · have e12:G.Adj (p.getVert 1) (p.getVert 2):=adjS (i:=1) (by omega)
     have e23:G.Adj (p.getVert 2) (p.getVert 3):=adjS (i:=2) (by omega)
     have e34:G.Adj (p.getVert 3) (p.getVert 4):=adjS (i:=3) (by omega)
     have hon1:∀ x,G.Adj (p.getVert 1) x->x∈p.support:=by
      intro x hx
      by_contra hnin
      have hd2:(p.drop 2).IsPath:=hp.drop 2
      have hu_d:u∉(p.drop 2).support:=by
       simpa [Walk.getVert_zero] using
        not_drop (k:=2) (t:=0) (by omega) (by decide:(0:ℕ)<2)
      let w0:G.Walk u v:=Walk.cons h2 (p.drop 2)
      have hw0:w0.IsPath:=hd2.cons hu_d (h:=h2)
      have hv1w:p.getVert 1∉w0.support:=by
       intro hmem
       simp only [w0,Walk.support_cons,List.mem_cons] at hmem
       rcases hmem with hmem|hmem
       · exact vert_ne_u (i:=1) (by omega) (by decide)
          (by simpa [Walk.getVert_zero] using hmem)
       · exact not_drop (k:=2) (t:=1) (by omega) (by decide:(1:ℕ)<2) hmem
      let w1:G.Walk (p.getVert 1) v:=Walk.cons hadj1.symm w0
      have hw1:w1.IsPath:=hw0.cons hv1w (h:=hadj1.symm)
      have hxw:x∉w1.support:=by
       intro hmem
       simp only [w1,w0,Walk.support_cons,List.mem_cons] at hmem
       rcases hmem with hmem|hmem|hmem
       · exact hnin (hmem.symm▸p.getVert_mem_support 1)
       · have h0:x=p.getVert 0:=by simpa [Walk.getVert_zero] using hmem
         exact hnin (h0.symm▸p.getVert_mem_support 0)
       · obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
         have hget:x=p.getVert (2+m):=by simpa [Walk.drop_getVert] using hm.symm
         exact hnin (hget.symm▸p.getVert_mem_support (2+m))
      let wx:G.Walk x v:=Walk.cons hx.symm w1
      have hwx:wx.IsPath:=hw1.cons hxw (h:=hx.symm)
      have hlonger:p.length<wx.length:=by
       simp [wx,w1,w0,Walk.length_cons,Walk.drop_length]
       omega
      exact (hmax x v _ hwx).not_gt hlonger
     have far1 {j:ℕ} (hge:7<=j) (hjN:j<=p.length)
       (hedge:G.Adj (p.getVert 1) (p.getVert j)):False:=by
      have htake_le:j-2<=(p.drop 2).length:=by
       rw [Walk.drop_length]
       omega
      let raw0:=(p.drop 2).take (j-2)
      have hraw0:raw0.IsPath:=(hp.drop 2).take (j-2)
      have hraw_len:raw0.length=j-2:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
      have hend:(p.drop 2).getVert (j-2)=p.getVert j:=by
       rw [Walk.drop_getVert]
       exact congr_arg p.getVert (by omega)
      let raw:G.Walk (p.getVert 2) (p.getVert j):=raw0.copy rfl hend
      have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
      have not_raw {t:ℕ} (ht:t<2):p.getVert t∉raw.support:=by
       intro hmem
       have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
       obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
       have hm2:m<=j-2:=by
        have hm0:m<=(j-2) ⊓ (p.drop 2).length:=by simpa [raw0,Walk.take_length] using hmle
        exact le_trans hm0 (Nat.min_le_left _ _)
       have hmin:(j-2) ⊓ m=m:=Nat.min_eq_right hm2
       have hget:p.getVert (2+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
       exact absurd hget
        (vert_ne (i:=2+m) (j:=t) (by omega) (by omega) (by omega))
      have hu_raw:u∉raw.support:=by
       intro hmem
       exact not_raw (t:=0) (by decide)
        (by simpa [Walk.getVert_zero] using hmem)
      let w0:G.Walk u (p.getVert j):=Walk.cons h2 raw
      have hw0:w0.IsPath:=hraw.cons hu_raw (h:=h2)
      have hv1w:p.getVert 1∉w0.support:=by
       intro hmem
       simp only [w0,Walk.support_cons,List.mem_cons] at hmem
       rcases hmem with hmem|hmem
       · exact vert_ne_u (i:=1) (by omega) (by decide)
          (by simpa [Walk.getVert_zero] using hmem)
       · exact not_raw (t:=1) (by decide) hmem
      let w1:G.Walk (p.getVert 1) (p.getVert j):=Walk.cons hadj1.symm w0
      have hw1:w1.IsPath:=hw0.cons hv1w (h:=hadj1.symm)
      have hlenw:7<=w1.length:=by
       have hrawlen:raw.length=j-2:=by simpa [raw,Walk.length_copy] using hraw_len
       simp [w1,w0,Walk.length_cons,hrawlen]
       omega
      exact false_of_path_back_long w1 hw1 hedge.symm hlenw hshort
     have close1
       (hno3e:¬ G.Adj (p.getVert 1) (p.getVert 3))
       (hno4e:¬ G.Adj (p.getVert 1) (p.getVert 4))
       (hno5e:¬ G.Adj (p.getVert 1) (p.getVert 5))
       (hno6e:¬ G.Adj (p.getVert 1) (p.getVert 6)):False:=by
      have hsub:nbh G (p.getVert 1)⊆({u,p.getVert 2}:Finset V):=by
       intro x hx
       have hxadj:G.Adj (p.getVert 1) x:=(mNb G _ x).mp hx
       obtain ⟨j,hj,hjle⟩ :=
        (Walk.mem_support_iff_exists_getVert).mp (hon1 x hxadj)
       have hjne:j≠1:=by
        intro hjeq
        apply hxadj.ne
        simpa [hjeq] using hj
       have hj6:j<=6:=by
        by_contra hge
        exact far1 (by omega) hjle (hj.symm▸hxadj)
       have hjc:j=0\/j=2\/j=3\/j=4\/j=5\/j=6:=by omega
       rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
       · exact Finset.mem_insert.mpr
          (Or.inl (by simpa [Walk.getVert_zero] using hj.symm))
       · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
       · exact (hno3e (hj.symm▸hxadj)).elim
       · exact (hno4e (hj.symm▸hxadj)).elim
       · exact (hno5e (hj.symm▸hxadj)).elim
       · exact (hno6e (hj.symm▸hxadj)).elim
      exact fewN
       (hmin.trans (G.minDegree_le_degree _)) hsub
     by_cases h5:G.Adj u (p.getVert 5)
     · by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
       · exact cyc4 hadj1 h13 e23.symm h2.symm
          (vert_ne_u (i:=3) (by omega) (by decide)).symm
          (vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide))
       · by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
         · exact cyc4 e12 e23 e34 h14.symm
            (vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide))
            (vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide))
         · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
           · exact cyc4 e12 h2.symm h5 h15.symm
              (vert_ne_u (i:=1) (by omega) (by decide))
              (vert_ne (i:=2) (j:=5) (by omega) (by omega) (by decide))
           · by_cases h16c:6<=p.length/\G.Adj (p.getVert 1) (p.getVert 6)
             · have e56:G.Adj (p.getVert 5) (p.getVert 6):=adjS (i:=5) (by omega)
               exact cyc4 hadj1.symm h5 e56 h16c.2.symm
                (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                (vert_ne_u (i:=6) (by omega) (by decide)).symm
             · have hno6:¬ G.Adj (p.getVert 1) (p.getVert 6):=by
                intro h
                have h6le:6<=p.length:=by
                 by_contra hlt
                 have heq:p.getVert 6=p.getVert 5:=by
                  rw [p.getVert_of_length_le (by omega:p.length<=6)]
                  rw [p.getVert_of_length_le (by omega:p.length<=5)]
                 exact h15 (heq▸h)
                exact h16c ⟨h6le,h⟩
               exact (close1 h13 h14 h15 hno6).elim
     · by_cases h6le:6<=p.length
       · have h6:G.Adj u (p.getVert 6):=by
          by_contra hno6u
          have hsub:nbh G u⊆({p.getVert 1,p.getVert 2}:Finset V):=by
           intro t ht
           have htadj:G.Adj u t:=(mNb G u t).mp ht
           obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
           have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
           have hne3:n≠3:=by
            intro h
            exact hno3 (h▸htadj')
           have hne4:n≠4:=by
            intro h
            have h4:G.Adj u (p.getVert (2+2)):=by simpa [show (2+2)=4 by decide] using (h▸htadj')
            exact hdiff ⟨2,by omega,h2,h4⟩
           have hne5:n≠5:=by
            intro h
            exact h5 (h▸htadj')
           have hne6:n≠6:=by
            intro h
            exact hno6u (h▸htadj')
           have hn12:n=1\/n=2:=by omega
           rcases hn12 with rfl|rfl
           · exact Finset.mem_insert.mpr (Or.inl hn.symm)
           · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
          exact fewN hdeg_u hsub
         by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
         · exact cyc4 hadj1 h13 e23.symm h2.symm
            (vert_ne_u (i:=3) (by omega) (by decide)).symm
            (vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide))
         · by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
           · exact cyc4 e12 e23 e34 h14.symm
              (vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide))
              (vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide))
           · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
             · have e56:G.Adj (p.getVert 5) (p.getVert 6):=adjS (i:=5) (by omega)
               exact cyc4 hadj1.symm h6 e56.symm h15.symm
                (vert_ne (i:=1) (j:=6) (by omega) (by omega) (by decide))
                (vert_ne_u (i:=5) (by omega) (by decide)).symm
             · by_cases h16:G.Adj (p.getVert 1) (p.getVert 6)
               · exact cyc4 e12 h2.symm h6 h16.symm
                  (vert_ne_u (i:=1) (by omega) (by decide))
                  (vert_ne (i:=2) (j:=6) (by omega) (by omega) (by decide))
               · exact (close1 h13 h14 h15 h16).elim
       · have hsub:nbh G u⊆({p.getVert 1,p.getVert 2}:Finset V):=by
          intro t ht
          have htadj:G.Adj u t:=(mNb G u t).mp ht
          obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
          have hn5:n<=5:=by omega
          have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
          have hne3:n≠3:=by
           intro h
           exact hno3 (h▸htadj')
          have hne4:n≠4:=by
           intro h
           have h4:G.Adj u (p.getVert (2+2)):=by simpa [show (2+2)=4 by decide] using (h▸htadj')
           exact hdiff ⟨2,by omega,h2,h4⟩
          have hne5:n≠5:=by
           intro h
           exact h5 (h▸htadj')
          have hn12:n=1\/n=2:=by omega
          rcases hn12 with rfl|rfl
          · exact Finset.mem_insert.mpr (Or.inl hn.symm)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
         exact (fewN hdeg_u hsub).elim
   · have e12:G.Adj (p.getVert 1) (p.getVert 2):=adjS (i:=1) (by omega)
     have e23:G.Adj (p.getVert 2) (p.getVert 3):=adjS (i:=2) (by omega)
     have e34:G.Adj (p.getVert 3) (p.getVert 4):=adjS (i:=3) (by omega)
     have e45:G.Adj (p.getVert 4) (p.getVert 5):=adjS (i:=4) (by omega)
     by_cases h4:G.Adj u (p.getVert 4)
     · have h5:G.Adj u (p.getVert 5):=by
        by_contra hno5
        have hsub:nbh G u⊆({p.getVert 1,p.getVert 4}:Finset V):=by
         intro t ht
         have htadj:G.Adj u t:=(mNb G u t).mp ht
         obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
         have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
         have hne2:n≠2:=by
          intro h
          exact h2 (h▸htadj')
         have hne3:n≠3:=by
          intro h
          exact hno3 (h▸htadj')
         have hne5:n≠5:=by
          intro h
          exact hno5 (h▸htadj')
         have hne6:n≠6:=by
          intro h
          have h6:G.Adj u (p.getVert (4+2)):=by simpa [show (4+2)=6 by decide] using (h▸htadj')
          exact hdiff ⟨4,by omega,h4,h6⟩
         have hn14:n=1\/n=4:=by omega
         rcases hn14 with rfl|rfl
         · exact Finset.mem_insert.mpr (Or.inl hn.symm)
         · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
        exact fewN hdeg_u hsub
       have hon1:∀ x,G.Adj (p.getVert 1) x->x∈p.support:=by
        intro x hx
        by_contra hnin
        let d5:=p.drop 5
        have hd5:d5.IsPath:=hp.drop 5
        have early {t:ℕ} (ht:t<5):p.getVert t∉d5.support :=
         not_drop (k:=5) (by omega) ht
        have hu:u∉d5.support:=by simpa [Walk.getVert_zero] using early (t:=0) (by decide:(0:ℕ)<5)
        let wU:G.Walk u v:=Walk.cons h5 d5
        have hwU:wU.IsPath:=hd5.cons hu (h:=h5)
        have hv4:p.getVert 4∉wU.support:=by
         intro hmem
         simp only [wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem
         · exact vert_ne_u (i:=4) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=4) (by decide) hmem
        let w4:G.Walk (p.getVert 4) v:=Walk.cons h4.symm wU
        have hw4:w4.IsPath:=hwU.cons hv4 (h:=h4.symm)
        have hv3:p.getVert 3∉w4.support:=by
         intro hmem
         simp only [w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem
         · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=3) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=3) (by decide) hmem
        let w3:G.Walk (p.getVert 3) v:=Walk.cons e34 w4
        have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
        have hv2:p.getVert 2∉w3.support:=by
         intro hmem
         simp only [w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem
         · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=2) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=2) (by decide) hmem
        let w2:G.Walk (p.getVert 2) v:=Walk.cons e23 w3
        have hw2:w2.IsPath:=hw3.cons hv2 (h:=e23)
        have hv1:p.getVert 1∉w2.support:=by
         intro hmem
         simp only [w2,w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem
         · exact vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=1) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=1) (by decide) hmem
        let w1:G.Walk (p.getVert 1) v:=Walk.cons e12 w2
        have hw1:w1.IsPath:=hw2.cons hv1 (h:=e12)
        have hxw:x∉w1.support:=by
         intro hmem
         simp only [w1,w2,w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem
         · exact hnin (hmem.symm▸p.getVert_mem_support 1)
         · exact hnin (hmem.symm▸p.getVert_mem_support 2)
         · exact hnin (hmem.symm▸p.getVert_mem_support 3)
         · exact hnin (hmem.symm▸p.getVert_mem_support 4)
         · have h0:x=p.getVert 0:=by simpa [Walk.getVert_zero] using hmem
           exact hnin (h0.symm▸p.getVert_mem_support 0)
         · obtain ⟨m,hm,_⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
           have hget:x=p.getVert (5+m):=by simpa [d5,Walk.drop_getVert] using hm.symm
           exact hnin (hget.symm▸p.getVert_mem_support (5+m))
        let wx:G.Walk x v:=Walk.cons hx.symm w1
        have hwx:wx.IsPath:=hw1.cons hxw (h:=hx.symm)
        have hlonger:p.length<wx.length:=by
         simp [wx,w1,w2,w3,w4,wU,d5,Walk.length_cons,Walk.drop_length]
         omega
        exact (hmax x v _ hwx).not_gt hlonger
       have far1 {j:ℕ} (hge:7<=j) (hjN:j<=p.length)
         (hedge:G.Adj (p.getVert 1) (p.getVert j)):False:=by
        have htake_le:j-5<=(p.drop 5).length:=by
         rw [Walk.drop_length]
         omega
        let raw0:=(p.drop 5).take (j-5)
        have hraw0:raw0.IsPath:=(hp.drop 5).take (j-5)
        have hraw_len:raw0.length=j-5:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
        have hend:(p.drop 5).getVert (j-5)=p.getVert j:=by
         rw [Walk.drop_getVert]
         exact congr_arg p.getVert (by omega)
        let raw:G.Walk (p.getVert 5) (p.getVert j):=raw0.copy rfl hend
        have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
        have not_raw {t:ℕ} (ht:t<5):p.getVert t∉raw.support:=by
         intro hmem
         have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
         obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
         have hm5:m<=j-5:=by
          have hm0:m<=(j-5) ⊓ (p.drop 5).length:=by simpa [raw0,Walk.take_length] using hmle
          exact le_trans hm0 (Nat.min_le_left _ _)
         have hmin:(j-5) ⊓ m=m:=Nat.min_eq_right hm5
         have hget:p.getVert (5+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
         exact absurd hget
          (vert_ne (i:=5+m) (j:=t) (by omega) (by omega) (by omega))
        have hu_raw:u∉raw.support:=by
         intro hmem
         exact not_raw (t:=0) (by decide)
          (by simpa [Walk.getVert_zero] using hmem)
        let wU:G.Walk u (p.getVert j):=Walk.cons h5 raw
        have hwU:wU.IsPath:=hraw.cons hu_raw (h:=h5)
        have hv4:p.getVert 4∉wU.support:=by
         intro hmem
         simp only [wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem
         · exact vert_ne_u (i:=4) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=4) (by decide) hmem
        let w4:G.Walk (p.getVert 4) (p.getVert j):=Walk.cons h4.symm wU
        have hw4:w4.IsPath:=hwU.cons hv4 (h:=h4.symm)
        have hv3:p.getVert 3∉w4.support:=by
         intro hmem
         simp only [w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem
         · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=3) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=3) (by decide) hmem
        let w3:G.Walk (p.getVert 3) (p.getVert j):=Walk.cons e34 w4
        have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
        have hv2:p.getVert 2∉w3.support:=by
         intro hmem
         simp only [w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem
         · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=2) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=2) (by decide) hmem
        let w2:G.Walk (p.getVert 2) (p.getVert j):=Walk.cons e23 w3
        have hw2:w2.IsPath:=hw3.cons hv2 (h:=e23)
        have hv1:p.getVert 1∉w2.support:=by
         intro hmem
         simp only [w2,w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem
         · exact vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=1) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=1) (by decide) hmem
        let w1:G.Walk (p.getVert 1) (p.getVert j):=Walk.cons e12 w2
        have hw1:w1.IsPath:=hw2.cons hv1 (h:=e12)
        have hrawlen:raw.length=j-5:=by simpa [raw,Walk.length_copy] using hraw_len
        have hlenw:7<=w1.length:=by
         simp [w1,w2,w3,w4,wU,Walk.length_cons,hrawlen]
         omega
        exact false_of_path_back_long w1 hw1 hedge.symm hlenw hshort
       have close145
         (hno3e:¬ G.Adj (p.getVert 1) (p.getVert 3))
         (hno4e:¬ G.Adj (p.getVert 1) (p.getVert 4))
         (hno5e:¬ G.Adj (p.getVert 1) (p.getVert 5))
         (hno6e:¬ G.Adj (p.getVert 1) (p.getVert 6)):False:=by
        have hsub:nbh G (p.getVert 1)⊆({u,p.getVert 2}:Finset V):=by
         intro x hx
         have hxadj:G.Adj (p.getVert 1) x:=(mNb G _ x).mp hx
         obtain ⟨j,hj,hjle⟩ :=
          (Walk.mem_support_iff_exists_getVert).mp (hon1 x hxadj)
         have hjne:j≠1:=by
          intro hjeq
          apply hxadj.ne
          simpa [hjeq] using hj
         have hj6:j<=6:=by
          by_contra hge
          exact far1 (by omega) hjle (hj.symm▸hxadj)
         have hjc:j=0\/j=2\/j=3\/j=4\/j=5\/j=6:=by omega
         rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
         · exact Finset.mem_insert.mpr
            (Or.inl (by simpa [Walk.getVert_zero] using hj.symm))
         · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
         · exact (hno3e (hj.symm▸hxadj)).elim
         · exact (hno4e (hj.symm▸hxadj)).elim
         · exact (hno5e (hj.symm▸hxadj)).elim
         · exact (hno6e (hj.symm▸hxadj)).elim
        exact fewN
         (hmin.trans (G.minDegree_le_degree _)) hsub
       by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
       · exact cyc4 hadj1 h13 e34 h4.symm
          (vert_ne_u (i:=3) (by omega) (by decide)).symm
          (vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide))
       · by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
         · exact cyc4 e12 e23 e34 h14.symm
            (vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide))
            (vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide))
         · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
           · exact cyc4 hadj1.symm h4 e45 h15.symm
              (vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide))
              (vert_ne_u (i:=5) (by omega) (by decide)).symm
           · by_cases h16c:6<=p.length/\G.Adj (p.getVert 1) (p.getVert 6)
             · have e56:G.Adj (p.getVert 5) (p.getVert 6):=adjS (i:=5) (by omega)
               exact cyc4 hadj1.symm h5 e56 h16c.2.symm
                (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                (vert_ne_u (i:=6) (by omega) (by decide)).symm
             · have hno6:¬ G.Adj (p.getVert 1) (p.getVert 6):=by
                intro h
                have h6le:6<=p.length:=by
                 by_contra hlt
                 have heq:p.getVert 6=p.getVert 5:=by
                  rw [p.getVert_of_length_le (by omega:p.length<=6)]
                  rw [p.getVert_of_length_le (by omega:p.length<=5)]
                 exact h15 (heq▸h)
                exact h16c ⟨h6le,h⟩
               exact (close145 h13 h14 h15 hno6).elim
     · have h6le:6<=p.length:=by
        by_contra hlt
        have hsub:nbh G u⊆({p.getVert 1,p.getVert 5}:Finset V):=by
         intro t ht
         have htadj:G.Adj u t:=(mNb G u t).mp ht
         obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
         have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
         have hn5:n<=5:=by omega
         have hne2:n≠2:=by
          intro h
          exact h2 (h▸htadj')
         have hne3:n≠3:=by
          intro h
          exact hno3 (h▸htadj')
         have hne4:n≠4:=by
          intro h
          exact h4 (h▸htadj')
         have hn15:n=1\/n=5:=by omega
         rcases hn15 with rfl|rfl
         · exact Finset.mem_insert.mpr (Or.inl hn.symm)
         · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
        exact fewN hdeg_u hsub
       have h5:G.Adj u (p.getVert 5):=by
        by_contra hno5
        have hsub:nbh G u⊆({p.getVert 1,p.getVert 6}:Finset V):=by
         intro t ht
         have htadj:G.Adj u t:=(mNb G u t).mp ht
         obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
         have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
         have hne2:n≠2:=by
          intro h
          exact h2 (h▸htadj')
         have hne3:n≠3:=by
          intro h
          exact hno3 (h▸htadj')
         have hne4:n≠4:=by
          intro h
          exact h4 (h▸htadj')
         have hne5:n≠5:=by
          intro h
          exact hno5 (h▸htadj')
         have hn16:n=1\/n=6:=by omega
         rcases hn16 with rfl|rfl
         · exact Finset.mem_insert.mpr (Or.inl hn.symm)
         · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
        exact fewN hdeg_u hsub
       have h6:G.Adj u (p.getVert 6):=by
        by_contra hno6u
        have hsub:nbh G u⊆({p.getVert 1,p.getVert 5}:Finset V):=by
         intro t ht
         have htadj:G.Adj u t:=(mNb G u t).mp ht
         obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
         have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
         have hne2:n≠2:=by
          intro h
          exact h2 (h▸htadj')
         have hne3:n≠3:=by
          intro h
          exact hno3 (h▸htadj')
         have hne4:n≠4:=by
          intro h
          exact h4 (h▸htadj')
         have hne6:n≠6:=by
          intro h
          exact hno6u (h▸htadj')
         have hn15:n=1\/n=5:=by omega
         rcases hn15 with rfl|rfl
         · exact Finset.mem_insert.mpr (Or.inl hn.symm)
         · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
        exact fewN hdeg_u hsub
       have e56:G.Adj (p.getVert 5) (p.getVert 6):=adjS (i:=5) (by omega)
       have hon1:∀ x,G.Adj (p.getVert 1) x->x∈p.support:=by
        intro x hx
        by_contra hnin
        let d6:=p.drop 6
        have hd6:d6.IsPath:=hp.drop 6
        have early {t:ℕ} (ht:t<6):p.getVert t∉d6.support :=
         not_drop (k:=6) (by omega) ht
        have hu:u∉d6.support:=by simpa [Walk.getVert_zero] using early (t:=0) (by decide:(0:ℕ)<6)
        let wU:G.Walk u v:=Walk.cons h6 d6
        have hwU:wU.IsPath:=hd6.cons hu (h:=h6)
        have hv5:p.getVert 5∉wU.support:=by
         intro hmem
         simp only [wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem
         · exact vert_ne_u (i:=5) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=5) (by decide) hmem
        let w5:G.Walk (p.getVert 5) v:=Walk.cons h5.symm wU
        have hw5:w5.IsPath:=hwU.cons hv5 (h:=h5.symm)
        have hv4:p.getVert 4∉w5.support:=by
         intro hmem
         simp only [w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem
         · exact vert_ne (i:=4) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=4) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=4) (by decide) hmem
        let w4:G.Walk (p.getVert 4) v:=Walk.cons e45 w5
        have hw4:w4.IsPath:=hw5.cons hv4 (h:=e45)
        have hv3:p.getVert 3∉w4.support:=by
         intro hmem
         simp only [w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem
         · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=3) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=3) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=3) (by decide) hmem
        let w3:G.Walk (p.getVert 3) v:=Walk.cons e34 w4
        have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
        have hv2:p.getVert 2∉w3.support:=by
         intro hmem
         simp only [w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem
         · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=2) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=2) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=2) (by decide) hmem
        let w2:G.Walk (p.getVert 2) v:=Walk.cons e23 w3
        have hw2:w2.IsPath:=hw3.cons hv2 (h:=e23)
        have hv1:p.getVert 1∉w2.support:=by
         intro hmem
         simp only [w2,w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem
         · exact vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=1) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact early (t:=1) (by decide) hmem
        let w1:G.Walk (p.getVert 1) v:=Walk.cons e12 w2
        have hw1:w1.IsPath:=hw2.cons hv1 (h:=e12)
        have hxw:x∉w1.support:=by
         intro hmem
         simp only [w1,w2,w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem|hmem
         · exact hnin (hmem.symm▸p.getVert_mem_support 1)
         · exact hnin (hmem.symm▸p.getVert_mem_support 2)
         · exact hnin (hmem.symm▸p.getVert_mem_support 3)
         · exact hnin (hmem.symm▸p.getVert_mem_support 4)
         · exact hnin (hmem.symm▸p.getVert_mem_support 5)
         · have h0:x=p.getVert 0:=by simpa [Walk.getVert_zero] using hmem
           exact hnin (h0.symm▸p.getVert_mem_support 0)
         · obtain ⟨m,hm,_⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
           have hget:x=p.getVert (6+m):=by simpa [d6,Walk.drop_getVert] using hm.symm
           exact hnin (hget.symm▸p.getVert_mem_support (6+m))
        let wx:G.Walk x v:=Walk.cons hx.symm w1
        have hwx:wx.IsPath:=hw1.cons hxw (h:=hx.symm)
        have hlonger:p.length<wx.length:=by
         simp [wx,w1,w2,w3,w4,w5,wU,d6,Walk.length_cons,Walk.drop_length]
         omega
        exact (hmax x v _ hwx).not_gt hlonger
       have far1 {j:ℕ} (hge:7<=j) (hjN:j<=p.length)
         (hedge:G.Adj (p.getVert 1) (p.getVert j)):False:=by
        have htake_le:j-6<=(p.drop 6).length:=by
         rw [Walk.drop_length]
         omega
        let raw0:=(p.drop 6).take (j-6)
        have hraw0:raw0.IsPath:=(hp.drop 6).take (j-6)
        have hraw_len:raw0.length=j-6:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
        have hend:(p.drop 6).getVert (j-6)=p.getVert j:=by
         rw [Walk.drop_getVert]
         exact congr_arg p.getVert (by omega)
        let raw:G.Walk (p.getVert 6) (p.getVert j):=raw0.copy rfl hend
        have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
        have not_raw {t:ℕ} (ht:t<6):p.getVert t∉raw.support:=by
         intro hmem
         have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
         obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
         have hm6:m<=j-6:=by
          have hm0:m<=(j-6) ⊓ (p.drop 6).length:=by simpa [raw0,Walk.take_length] using hmle
          exact le_trans hm0 (Nat.min_le_left _ _)
         have hmin:(j-6) ⊓ m=m:=Nat.min_eq_right hm6
         have hget:p.getVert (6+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
         exact absurd hget
          (vert_ne (i:=6+m) (j:=t) (by omega) (by omega) (by omega))
        have hu_raw:u∉raw.support:=by
         intro hmem
         exact not_raw (t:=0) (by decide)
          (by simpa [Walk.getVert_zero] using hmem)
        let wU:G.Walk u (p.getVert j):=Walk.cons h6 raw
        have hwU:wU.IsPath:=hraw.cons hu_raw (h:=h6)
        have hv5:p.getVert 5∉wU.support:=by
         intro hmem
         simp only [wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem
         · exact vert_ne_u (i:=5) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=5) (by decide) hmem
        let w5:G.Walk (p.getVert 5) (p.getVert j):=Walk.cons h5.symm wU
        have hw5:w5.IsPath:=hwU.cons hv5 (h:=h5.symm)
        have hv4:p.getVert 4∉w5.support:=by
         intro hmem
         simp only [w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem
         · exact vert_ne (i:=4) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=4) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=4) (by decide) hmem
        let w4:G.Walk (p.getVert 4) (p.getVert j):=Walk.cons e45 w5
        have hw4:w4.IsPath:=hw5.cons hv4 (h:=e45)
        have hv3:p.getVert 3∉w4.support:=by
         intro hmem
         simp only [w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem
         · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=3) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=3) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=3) (by decide) hmem
        let w3:G.Walk (p.getVert 3) (p.getVert j):=Walk.cons e34 w4
        have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
        have hv2:p.getVert 2∉w3.support:=by
         intro hmem
         simp only [w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem
         · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=2) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=2) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=2) (by decide) hmem
        let w2:G.Walk (p.getVert 2) (p.getVert j):=Walk.cons e23 w3
        have hw2:w2.IsPath:=hw3.cons hv2 (h:=e23)
        have hv1:p.getVert 1∉w2.support:=by
         intro hmem
         simp only [w2,w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
         rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem
         · exact vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
         · exact vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide) hmem
         · exact vert_ne_u (i:=1) (by omega) (by decide)
            (by simpa [Walk.getVert_zero] using hmem)
         · exact not_raw (t:=1) (by decide) hmem
        let w1:G.Walk (p.getVert 1) (p.getVert j):=Walk.cons e12 w2
        have hw1:w1.IsPath:=hw2.cons hv1 (h:=e12)
        have hrawlen:raw.length=j-6:=by simpa [raw,Walk.length_copy] using hraw_len
        have hlenw:7<=w1.length:=by
         simp [w1,w2,w3,w4,w5,wU,Walk.length_cons,hrawlen]
         omega
        exact false_of_path_back_long w1 hw1 hedge.symm hlenw hshort
       by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
       · exact cyc4 e12 e23 e34 h14.symm
          (vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide))
          (vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide))
       · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
         · exact cyc4 hadj1 h15 e56 h6.symm
            (vert_ne_u (i:=5) (by omega) (by decide)).symm
            (vert_ne (i:=1) (j:=6) (by omega) (by omega) (by decide))
         · by_cases h16:G.Adj (p.getVert 1) (p.getVert 6)
           · exact cyc4 hadj1.symm h5 e56 h16.symm
              (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
              (vert_ne_u (i:=6) (by omega) (by decide)).symm
           · by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
             · have hon2:∀ x,G.Adj (p.getVert 2) x->x∈p.support:=by
                intro x hx
                by_contra hnin
                let d6:=p.drop 6
                have hd6:d6.IsPath:=hp.drop 6
                have early {t:ℕ} (ht:t<6):p.getVert t∉d6.support :=
                 not_drop (k:=6) (by omega) ht
                have hu:u∉d6.support:=by
                 simpa [Walk.getVert_zero] using
                  early (t:=0) (by decide:(0:ℕ)<6)
                let wU:G.Walk u v:=Walk.cons h6 d6
                have hwU:wU.IsPath:=hd6.cons hu (h:=h6)
                have hv5:p.getVert 5∉wU.support:=by
                 intro hmem
                 simp only [wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem
                 · exact vert_ne_u (i:=5) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=5) (by decide) hmem
                let w5:G.Walk (p.getVert 5) v:=Walk.cons h5.symm wU
                have hw5:w5.IsPath:=hwU.cons hv5 (h:=h5.symm)
                have hv4:p.getVert 4∉w5.support:=by
                 intro hmem
                 simp only [w5,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem
                 · exact vert_ne (i:=4) (j:=5) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=4) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=4) (by decide) hmem
                let w4:G.Walk (p.getVert 4) v:=Walk.cons e45 w5
                have hw4:w4.IsPath:=hw5.cons hv4 (h:=e45)
                have hv3:p.getVert 3∉w4.support:=by
                 intro hmem
                 simp only [w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem
                 · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=3) (j:=5) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=3) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=3) (by decide) hmem
                let w3:G.Walk (p.getVert 3) v:=Walk.cons e34 w4
                have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
                let w1:G.Walk (p.getVert 1) v:=Walk.cons h13 w3
                have hw1:w1.IsPath:=by
                 have hv1:p.getVert 1∉w3.support:=by
                  intro hmem
                  simp only [w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
                  rcases hmem with hmem|hmem|hmem|hmem|hmem
                  · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
                  · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
                  · exact vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide) hmem
                  · exact vert_ne_u (i:=1) (by omega) (by decide)
                     (by simpa [Walk.getVert_zero] using hmem)
                  · exact early (t:=1) (by decide) hmem
                 exact hw3.cons hv1 (h:=h13)
                have hv2:p.getVert 2∉w1.support:=by
                 intro hmem
                 simp only [w1,w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem
                 · exact vert_ne (i:=2) (j:=1) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=5) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=2) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=2) (by decide) hmem
                let w2:G.Walk (p.getVert 2) v:=Walk.cons e12.symm w1
                have hw2:w2.IsPath:=hw1.cons hv2 (h:=e12.symm)
                have hxw:x∉w2.support:=by
                 intro hmem
                 simp only [w2,w1,w3,w4,w5,wU,Walk.support_cons,
                  List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem|hmem
                 · exact hnin (hmem.symm▸p.getVert_mem_support 2)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 1)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 3)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 4)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 5)
                 · have h0:x=p.getVert 0:=by simpa [Walk.getVert_zero] using hmem
                   exact hnin (h0.symm▸p.getVert_mem_support 0)
                 · obtain ⟨m,hm,_⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
                   have hget:x=p.getVert (6+m):=by simpa [d6,Walk.drop_getVert] using hm.symm
                   exact hnin (hget.symm▸p.getVert_mem_support (6+m))
                let wx:G.Walk x v:=Walk.cons hx.symm w2
                have hwx:wx.IsPath:=hw2.cons hxw (h:=hx.symm)
                have hlonger:p.length<wx.length:=by
                 simp [wx,w2,w1,w3,w4,w5,wU,d6,Walk.length_cons,Walk.drop_length]
                 omega
                exact (hmax x v _ hwx).not_gt hlonger
               have far2 {j:ℕ} (hge:7<=j) (hjN:j<=p.length)
                 (hedge:G.Adj (p.getVert 2) (p.getVert j)):False:=by
                have htake_le:j-6<=(p.drop 6).length:=by
                 rw [Walk.drop_length]
                 omega
                let raw0:=(p.drop 6).take (j-6)
                have hraw0:raw0.IsPath:=(hp.drop 6).take (j-6)
                have hraw_len:raw0.length=j-6:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
                have hend:(p.drop 6).getVert (j-6)=p.getVert j:=by
                 rw [Walk.drop_getVert]
                 exact congr_arg p.getVert (by omega)
                let raw:G.Walk (p.getVert 6) (p.getVert j):=raw0.copy rfl hend
                have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
                have not_raw {t:ℕ} (ht:t<6):p.getVert t∉raw.support:=by
                 intro hmem
                 have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
                 obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
                 have hm6:m<=j-6:=by
                  have hm0:m<=(j-6) ⊓ (p.drop 6).length:=by simpa [raw0,Walk.take_length] using hmle
                  exact le_trans hm0 (Nat.min_le_left _ _)
                 have hmin:(j-6) ⊓ m=m:=Nat.min_eq_right hm6
                 have hget:p.getVert (6+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
                 exact absurd hget
                  (vert_ne (i:=6+m) (j:=t) (by omega) (by omega) (by omega))
                have hu_raw:u∉raw.support:=by
                 intro hmem
                 exact not_raw (t:=0) (by decide)
                  (by simpa [Walk.getVert_zero] using hmem)
                let wU:G.Walk u (p.getVert j):=Walk.cons h6 raw
                have hwU:wU.IsPath:=hraw.cons hu_raw (h:=h6)
                have hv5:p.getVert 5∉wU.support:=by
                 intro hmem
                 simp only [wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem
                 · exact vert_ne_u (i:=5) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact not_raw (t:=5) (by decide) hmem
                let w5:G.Walk (p.getVert 5) (p.getVert j):=Walk.cons h5.symm wU
                have hw5:w5.IsPath:=hwU.cons hv5 (h:=h5.symm)
                have hv4:p.getVert 4∉w5.support:=by
                 intro hmem
                 simp only [w5,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem
                 · exact vert_ne (i:=4) (j:=5) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=4) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact not_raw (t:=4) (by decide) hmem
                let w4:G.Walk (p.getVert 4) (p.getVert j):=Walk.cons e45 w5
                have hw4:w4.IsPath:=hw5.cons hv4 (h:=e45)
                have hv3:p.getVert 3∉w4.support:=by
                 intro hmem
                 simp only [w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem
                 · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=3) (j:=5) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=3) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact not_raw (t:=3) (by decide) hmem
                let w3:G.Walk (p.getVert 3) (p.getVert j):=Walk.cons e34 w4
                have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
                let w1:G.Walk (p.getVert 1) (p.getVert j):=Walk.cons h13 w3
                have hw1:w1.IsPath:=by
                 have hv1:p.getVert 1∉w3.support:=by
                  intro hmem
                  simp only [w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
                  rcases hmem with hmem|hmem|hmem|hmem|hmem
                  · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
                  · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
                  · exact vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide) hmem
                  · exact vert_ne_u (i:=1) (by omega) (by decide)
                     (by simpa [Walk.getVert_zero] using hmem)
                  · exact not_raw (t:=1) (by decide) hmem
                 exact hw3.cons hv1 (h:=h13)
                have hv2:p.getVert 2∉w1.support:=by
                 intro hmem
                 simp only [w1,w3,w4,w5,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem
                 · exact vert_ne (i:=2) (j:=1) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=5) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=2) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact not_raw (t:=2) (by decide) hmem
                let w2:G.Walk (p.getVert 2) (p.getVert j):=Walk.cons e12.symm w1
                have hw2:w2.IsPath:=hw1.cons hv2 (h:=e12.symm)
                have hrawlen:raw.length=j-6:=by simpa [raw,Walk.length_copy] using hraw_len
                have hlenw:7<=w2.length:=by
                 simp [w2,w1,w3,w4,w5,wU,Walk.length_cons,hrawlen]
                 omega
                exact false_of_path_back_long w2 hw2 hedge.symm hlenw hshort
               by_cases h20:G.Adj (p.getVert 2) u
               · exact cyc4 hadj1 h13 e23.symm h20
                  (vert_ne_u (i:=3) (by omega) (by decide)).symm
                  (vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide))
               · by_cases h24:G.Adj (p.getVert 2) (p.getVert 4)
                 · exact cyc4 e12 h24 e34.symm h13.symm
                    (vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide))
                    (vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide))
                 · by_cases h25:G.Adj (p.getVert 2) (p.getVert 5)
                   · exact cyc4 hadj1 e12 h25 h5.symm
                      (vert_ne_u (i:=2) (by omega) (by decide)).symm
                      (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                   · by_cases h26:G.Adj (p.getVert 2) (p.getVert 6)
                     · exact cyc4 hadj1 e12 h26 h6.symm
                        (vert_ne_u (i:=2) (by omega) (by decide)).symm
                        (vert_ne (i:=1) (j:=6) (by omega) (by omega) (by decide))
                     · have hsub:nbh G (p.getVert 2) ⊆
                         ({p.getVert 1,p.getVert 3}:Finset V):=by
                        intro x hx
                        have hxadj:G.Adj (p.getVert 2) x :=
                         (mNb G _ x).mp hx
                        obtain ⟨j,hj,hjle⟩ :=
                         (Walk.mem_support_iff_exists_getVert).mp (hon2 x hxadj)
                        have hjne:j≠2:=by
                         intro hjeq
                         apply hxadj.ne
                         simpa [hjeq] using hj
                        have hj6:j<=6:=by
                         by_contra hge
                         exact far2 (by omega) hjle (hj.symm▸hxadj)
                        have hjc:j=0\/j=1\/j=3\/j=4\/j=5\/j=6:=by omega
                        rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
                        · have hadj0:G.Adj (p.getVert 2) (p.getVert 0):=hj.symm▸hxadj
                          exact (h20 (by simpa [Walk.getVert_zero] using hadj0)).elim
                        · exact Finset.mem_insert.mpr (Or.inl hj.symm)
                        · exact Finset.mem_insert.mpr
                           (Or.inr (Finset.mem_singleton.mpr hj.symm))
                        · exact (h24 (hj.symm▸hxadj)).elim
                        · exact (h25 (hj.symm▸hxadj)).elim
                        · exact (h26 (hj.symm▸hxadj)).elim
                       exact (fewN
                        (hmin.trans (G.minDegree_le_degree _)) hsub).elim
             · have hsub:nbh G (p.getVert 1) ⊆
                 ({u,p.getVert 2}:Finset V):=by
                intro x hx
                have hxadj:G.Adj (p.getVert 1) x:=(mNb G _ x).mp hx
                obtain ⟨j,hj,hjle⟩ :=
                 (Walk.mem_support_iff_exists_getVert).mp (hon1 x hxadj)
                have hjne:j≠1:=by
                 intro hjeq
                 apply hxadj.ne
                 simpa [hjeq] using hj
                have hj6:j<=6:=by
                 by_contra hge
                 exact far1 (by omega) hjle (hj.symm▸hxadj)
                have hjc:j=0\/j=2\/j=3\/j=4\/j=5\/j=6:=by omega
                rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
                · exact Finset.mem_insert.mpr
                   (Or.inl (by simpa [Walk.getVert_zero] using hj.symm))
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
                · exact (h13 (hj.symm▸hxadj)).elim
                · exact (h14 (hj.symm▸hxadj)).elim
                · exact (h15 (hj.symm▸hxadj)).elim
                · exact (h16 (hj.symm▸hxadj)).elim
               exact (fewN
                (hmin.trans (G.minDegree_le_degree _)) hsub).elim
theorem cyc8n
  {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
  (hmin:3<=G.minDegree)
  (hshort:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=8) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 by_cases hex:∃ (w:V) (c:G.Walk w w),c.IsCycle/\c.length=8
 · obtain ⟨w,c,hc,hlen⟩:=hex
   exact ⟨3,w,c,by decide,hc,by rw [hlen]; decide⟩
 · have h7:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=7:=by
    intro w c hc
    have hle8:=hshort w c hc
    have hne8:c.length≠8:=by
     intro hlen
     exact hex ⟨w,c,hc,hlen⟩
    omega
   exact cyc7 G hmin h7
private lemma false_of_path_back_ge_ten
  {V:Type} {G:SimpleGraph V} {a b:V} (w:G.Walk a b) (hw:w.IsPath)
  (hback:G.Adj b a) (hge:10<=w.length)
  (hshort:∀ (x:V) (c:G.Walk x x),c.IsCycle->c.length<=10):False:=by
 have hc:=isCycle_of_path_edge w hw hback (by omega)
 have hlen:(w.append (Walk.cons hback Walk.nil)).length=w.length+1:=by simp [Walk.length_append,Walk.length_cons,Walk.length_nil]
 have:=hshort _ _ hc
 omega
private lemma cycle_from_span
  {V:Type} {G:SimpleGraph V} {a b:V} (w:G.Walk a b) (hw:w.IsPath)
  (hback:G.Adj b a) (hlen:w.length=3\/w.length=7) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 have hc:=isCycle_of_path_edge w hw hback (by omega)
 have htot:(w.append (Walk.cons hback Walk.nil)).length=w.length+1:=by simp [Walk.length_append,Walk.length_cons,Walk.length_nil]
 rcases hlen with hlen|hlen
 · exact ⟨2,a,w.append (Walk.cons hback Walk.nil),by decide,hc,by rw [htot,hlen]; decide⟩
 · exact ⟨3,a,w.append (Walk.cons hback Walk.nil),by decide,hc,by rw [htot,hlen]; decide⟩
private lemma append_paths {V:Type} {G:SimpleGraph V} {a b c:V}
  {p:G.Walk a b} {q:G.Walk b c} (hp:p.IsPath) (hq:q.IsPath)
  (hdis:∀ x∈p.support,x∈q.support->x=b):(p.append q).IsPath:=by
 rw [Walk.isPath_def,Walk.support_append]
 refine List.Nodup.append hp.support_nodup ?_ ?_
 · have hnod:=hq.support_nodup
   rw [<- Walk.cons_tail_support q] at hnod
   exact (List.nodup_cons.mp hnod).2
 · rw [List.disjoint_left]
   intro x hx hxt
   have hxq:x∈q.support:=List.mem_of_mem_tail hxt
   have hxeq:x=b:=hdis x hx hxq
   have hnod:=hq.support_nodup
   rw [<- Walk.cons_tail_support q] at hnod
   exact (List.nodup_cons.mp hnod).1 (hxeq▸hxt)
private lemma extend_along {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath) {k j:ℕ} (hkj:k<=j) (hj:j<=p.length)
  {c:V} (pre:G.Walk c (p.getVert k)) (hpre:pre.IsPath)
  (hdis:∀ x∈pre.support,∀ m,m<=j-k->x=p.getVert (k+m)->x=p.getVert k)
  (hon:∀ y∈pre.support,y∈p.support) :
  ∃ w:G.Walk c (p.getVert j),w.IsPath/\w.length=pre.length+(j-k) /\
   ∀ y∈w.support,y∈p.support:=by
 have htake:j-k<=(p.drop k).length:=by rw [Walk.drop_length]; omega
 let raw0:=(p.drop k).take (j-k)
 have hraw0:raw0.IsPath:=(Walk.IsPath.drop hp k).take (j-k)
 have hraw_len:raw0.length=j-k:=by rw [Walk.take_length,Nat.min_eq_left htake]
 have hend:(p.drop k).getVert (j-k)=p.getVert j:=by
  rw [Walk.drop_getVert]
  exact congr_arg p.getVert (by omega)
 let raw:G.Walk (p.getVert k) (p.getVert j):=raw0.copy rfl hend
 have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
 have honly:∀ x∈pre.support,x∈raw.support->x=p.getVert k:=by
  intro x hx hmem
  have hmem0:x∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
  obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem0
  have hmK:m<=j-k:=by
   have hm0:m<=(j-k) ⊓ (p.drop k).length:=by simpa [raw0,Walk.take_length] using hmle
   exact le_trans hm0 (Nat.min_le_left _ _)
  have hmin:(j-k) ⊓ m=m:=Nat.min_eq_right hmK
  have hget:p.getVert (k+m)=x:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
  exact hdis x hx m hmK hget.symm
 have hraw_on:∀ y∈raw.support,y∈p.support:=by
  intro y hy
  have hy0:y∈raw0.support:=by simpa [raw,Walk.support_copy] using hy
  obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hy0
  have hmK:m<=j-k:=by
   have hm0:m<=(j-k) ⊓ (p.drop k).length:=by simpa [raw0,Walk.take_length] using hmle
   exact le_trans hm0 (Nat.min_le_left _ _)
  have hmin:(j-k) ⊓ m=m:=Nat.min_eq_right hmK
  have hget:y=p.getVert (k+m):=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm.symm
  simpa [hget] using p.getVert_mem_support (k+m)
 refine ⟨pre.append raw,append_paths hpre hraw honly,?_,?_⟩
 · have hrawlen:raw.length=j-k:=by simpa [raw,Walk.length_copy] using hraw_len
   simp [Walk.length_append,hrawlen]
 · intro y hy
   rw [Walk.support_append] at hy
   simp only [List.mem_append] at hy
   rcases hy with hy|hy
   · exact hon y hy
   · exact hraw_on y (List.mem_of_mem_tail hy)
private lemma extend_indexed {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath) (idx:List ℕ) {c:V} (k j:ℕ)
  (hk:∀ i∈idx,i<k) (hkj:k<=j) (hj:j<=p.length)
  (pre:G.Walk c (p.getVert k)) (hpre:pre.IsPath)
  (hsup:pre.support=List.map p.getVert (idx ++ [k])) :
  ∃ w:G.Walk c (p.getVert j),w.IsPath/\w.length=pre.length+(j-k) /\
   ∀ y∈w.support,y∈p.support:=by
 refine extend_along p hp hkj hj pre hpre ?_ ?_
 · intro x hx m hm heq
   have hmem:x∈List.map p.getVert (idx ++ [k]):=by simpa [hsup] using hx
   obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hmem
   have hiN:i<=p.length:=by
    have hik:i<=k:=by
     simp only [List.mem_append,List.mem_singleton] at hi
     rcases hi with hi|rfl
     · exact le_of_lt (hk i hi)
     · exact le_rfl
    exact le_trans hik (le_trans hkj hj)
   have hmN:k+m<=p.length:=by omega
   have heqi:i=k+m:=hp.getVert_injOn hiN hmN heq
   simp only [List.mem_append,List.mem_singleton] at hi
   rcases hi with hi|rfl
   · have:i<k:=hk i hi
     omega
   · have hm0:m=0:=by omega
     simpa [hm0] using heq
 · intro y hy
   have hmem:y∈List.map p.getVert (idx ++ [k]):=by simpa [hsup] using hy
   obtain ⟨i,-,rfl⟩:=List.mem_map.mp hmem
   exact p.getVert_mem_support i
private lemma escape_indexed {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath) (idx:List ℕ) {c x:V} (k:ℕ)
  (hk:∀ i∈idx,i<k) (hkp:k<=p.length)
  (pre:G.Walk c (p.getVert k)) (hpre:pre.IsPath)
  (hsup:pre.support=List.map p.getVert (idx ++ [k]))
  (hlenpre:pre.length=k) (hx:G.Adj x c) (hnin:x∉p.support) :
  ∃ w:G.Walk x v,w.IsPath/\p.length<w.length:=by
 obtain ⟨w,hw,hlen,hon⟩ :=
  extend_indexed p hp idx k p.length hk hkp (le_refl _) pre hpre hsup
 have hxw:x∉w.support:=fun h=>hnin (hon x h)
 have hv:p.getVert p.length=v:=p.getVert_length
 let wx:G.Walk x v:=(Walk.cons hx w).copy rfl hv
 have hwx:wx.IsPath:=by simpa [wx,Walk.isPath_def,Walk.support_copy] using (hw.cons hxw (h:=hx))
 refine ⟨wx,hwx,?_⟩
 simp [wx,Walk.length_copy,Walk.length_cons,hlen,hlenpre]
 omega
private lemma path_succ
  {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (i:ℕ) (hi:i<p.length:=by omega) :
  G.Adj (p.getVert i) (p.getVert (i+1)) :=
 p.adj_getVert_succ (i:=i) hi
private lemma p4
  {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath)
  (i0 i1 i2 i3:ℕ)
  (h01:G.Adj (p.getVert i0) (p.getVert i1))
  (h12:G.Adj (p.getVert i1) (p.getVert i2))
  (h23:G.Adj (p.getVert i2) (p.getVert i3))
  (h30:G.Adj (p.getVert i3) (p.getVert i0))
  (h0:i0<=p.length:=by omega) (h1:i1<=p.length:=by omega)
  (h2:i2<=p.length:=by omega) (h3:i3<=p.length:=by omega)
  (hne02:i0≠i2:=by decide) (hne13:i1≠i3:=by decide) :
  ∃ (k:ℕ) (w:V) (c:G.Walk w w),2<=k/\c.IsCycle/\c.length=2^k:=by
 obtain ⟨w,c,hc,hlen⟩:=e4 h01 h12 h23 h30
  (fun h=>hne02 (hp.getVert_injOn h0 h2 h))
  (fun h=>hne13 (hp.getVert_injOn h1 h3 h))
 exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
private lemma p8
  {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath)
  (i0 i1 i2 i3 i4 i5 i6 i7:ℕ)
  (h01:G.Adj (p.getVert i0) (p.getVert i1)) (h12:G.Adj (p.getVert i1) (p.getVert i2))
  (h23:G.Adj (p.getVert i2) (p.getVert i3)) (h34:G.Adj (p.getVert i3) (p.getVert i4))
  (h45:G.Adj (p.getVert i4) (p.getVert i5)) (h56:G.Adj (p.getVert i5) (p.getVert i6))
  (h67:G.Adj (p.getVert i6) (p.getVert i7)) (h70:G.Adj (p.getVert i7) (p.getVert i0))
  (h0:i0<=p.length:=by omega) (h1:i1<=p.length:=by omega)
  (h2:i2<=p.length:=by omega) (h3:i3<=p.length:=by omega)
  (h4:i4<=p.length:=by omega) (h5:i5<=p.length:=by omega)
  (h6:i6<=p.length:=by omega) (h7:i7<=p.length:=by omega)
  (hidx:([i0,i1,i2,i3,i4,i5,i6,i7]:List ℕ).Nodup:=by decide) :
  ∃ (k:ℕ) (w:V) (c:G.Walk w w),2<=k/\c.IsCycle/\c.length=2^k:=by
 have hnodup:([p.getVert i0,p.getVert i1,p.getVert i2,p.getVert i3,
   p.getVert i4,p.getVert i5,p.getVert i6,p.getVert i7]:List V).Nodup:=by
  have hmap:(List.map p.getVert [i0,i1,i2,i3,i4,i5,i6,i7]).Nodup :=
   List.Nodup.map_on
    (fun a ha b hb heq=>by
     have haN:a<=p.length:=by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
     have hbN:b<=p.length:=by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
     exact hp.getVert_injOn haN hbN heq)
    hidx
  simpa using hmap
 obtain ⟨w,c,hc,hlen⟩ :=
  e8 h01 h12 h23 h34 h45 h56 h67 h70 hnodup
 exact ⟨3,w,c,by decide,hc,by rw [hlen]; decide⟩
private lemma spine_of_nine
  {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath)
  (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9:ℕ)
  (h0:i0<=p.length) (h1:i1<=p.length) (h2:i2<=p.length) (h3:i3<=p.length)
  (h4:i4<=p.length) (h5:i5<=p.length) (h6:i6<=p.length) (h7:i7<=p.length)
  (h8:i8<=p.length) (h9:i9<=p.length)
  (e01:G.Adj (p.getVert i0) (p.getVert i1)) (e12:G.Adj (p.getVert i1) (p.getVert i2))
  (e23:G.Adj (p.getVert i2) (p.getVert i3)) (e34:G.Adj (p.getVert i3) (p.getVert i4))
  (e45:G.Adj (p.getVert i4) (p.getVert i5)) (e56:G.Adj (p.getVert i5) (p.getVert i6))
  (e67:G.Adj (p.getVert i6) (p.getVert i7)) (e78:G.Adj (p.getVert i7) (p.getVert i8))
  (e89:G.Adj (p.getVert i8) (p.getVert i9))
  (hidx:([i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]:List ℕ).Nodup:=by decide) :
  ∃ pre:G.Walk (p.getVert i0) (p.getVert i9),
   pre.IsPath/\pre.length=9 /\
   pre.support=List.map p.getVert [i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]:=by
 have le_of {a:ℕ} (ha:a∈[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]):a<=p.length:=by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
 have hnodup:(List.map p.getVert [i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]).Nodup :=
  List.Nodup.map_on (fun a ha b hb heq=>hp.getVert_injOn (le_of ha) (le_of hb) heq) hidx
 let w8:G.Walk (p.getVert i8) (p.getVert i9):=Walk.cons e89 Walk.nil
 let w7:G.Walk (p.getVert i7) (p.getVert i9):=Walk.cons e78 w8
 let w6:G.Walk (p.getVert i6) (p.getVert i9):=Walk.cons e67 w7
 let w5:G.Walk (p.getVert i5) (p.getVert i9):=Walk.cons e56 w6
 let w4:G.Walk (p.getVert i4) (p.getVert i9):=Walk.cons e45 w5
 let w3:G.Walk (p.getVert i3) (p.getVert i9):=Walk.cons e34 w4
 let w2:G.Walk (p.getVert i2) (p.getVert i9):=Walk.cons e23 w3
 let w1:G.Walk (p.getVert i1) (p.getVert i9):=Walk.cons e12 w2
 let w0:G.Walk (p.getVert i0) (p.getVert i9):=Walk.cons e01 w1
 refine ⟨w0,?_,?_,?_⟩
 · apply Walk.IsPath.mk'
   simpa [w0,w1,w2,w3,w4,w5,w6,w7,w8,Walk.support_cons,Walk.support_nil,
    List.map] using hnodup
 · simp [w0,w1,w2,w3,w4,w5,w6,w7,w8,Walk.length_cons,Walk.length_nil]
 · simp [w0,w1,w2,w3,w4,w5,w6,w7,w8,Walk.support_cons,Walk.support_nil,List.map]
private lemma false_off_of_spine
  {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (hp:p.IsPath)
  (hmax:∀ (x y:V) (q:G.Walk x y),q.IsPath->q.length<=p.length)
  (idx:List ℕ) {c x:V} (k:ℕ)
  (hk:∀ i∈idx,i<k) (hkp:k<=p.length)
  (pre:G.Walk c (p.getVert k)) (hpre:pre.IsPath)
  (hsup:pre.support=List.map p.getVert (idx ++ [k]))
  (hlenpre:pre.length=k) (hx:G.Adj x c) (hnin:x∉p.support):False:=by
 obtain ⟨w,hw,hlt⟩ :=
  escape_indexed p hp idx k hk hkp pre hpre hsup hlenpre hx hnin
 exact (hmax x v w hw).not_gt hlt
private lemma false_far_of_spine
  {V:Type} {G:SimpleGraph V} {u v c:V}
  (p:G.Walk u v) (hp:p.IsPath)
  (idx:List ℕ) (k:ℕ)
  (hk:∀ i∈idx,i<k) (hkp:k<=p.length)
  (pre:G.Walk c (p.getVert k)) (hpre:pre.IsPath)
  (hsup:pre.support=List.map p.getVert (idx ++ [k]))
  (hlenpre:pre.length=k) (j:ℕ) (hkj:k<=j) (hj:j<=p.length) (hge:10<=j)
  (hback:G.Adj (p.getVert j) c)
  (hshort:∀ (x:V) (w:G.Walk x x),w.IsCycle->w.length<=10):False:=by
 obtain ⟨w,hw,hlen,-⟩:=extend_indexed p hp idx k j hk hkj hj pre hpre hsup
 have hlen10:10<=w.length:=by
  rw [hlen,hlenpre]
  omega
 exact false_of_path_back_ge_ten w hw hback hlen10 hshort
private lemma degH
  {V:Type} {G:SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {u v:V} (p:G.Walk u v) (hp:p.IsPath)
  (hmax:∀ (x y:V) (q:G.Walk x y),q.IsPath->q.length<=p.length)
  (hmin:3<=G.minDegree)
  (hshort:∀ (x:V) (w:G.Walk x x),w.IsCycle->w.length<=10)
  (hP9:9<=p.length) (a b:ℕ)
  (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9:ℕ)
  (e01:G.Adj (p.getVert i0) (p.getVert i1)) (e12:G.Adj (p.getVert i1) (p.getVert i2))
  (e23:G.Adj (p.getVert i2) (p.getVert i3)) (e34:G.Adj (p.getVert i3) (p.getVert i4))
  (e45:G.Adj (p.getVert i4) (p.getVert i5)) (e56:G.Adj (p.getVert i5) (p.getVert i6))
  (e67:G.Adj (p.getVert i6) (p.getVert i7)) (e78:G.Adj (p.getVert i7) (p.getVert i8))
  (e89:G.Adj (p.getVert i8) (p.getVert i9))
  (hneg:∀ j,j<=9->j≠i0->j≠a->j≠b->¬ G.Adj (p.getVert i0) (p.getVert j))
  (hsmall:∀ k∈[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9],k<=9:=by decide)
  (hlt:∀ k∈[i0,i1,i2,i3,i4,i5,i6,i7,i8],k<9:=by decide)
  (hi9:i9=9:=by decide)
  (hidx:([i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]:List ℕ).Nodup:=by decide) :
  False:=by
 have bd (k:ℕ) (hk:k∈[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]):k<=p.length :=
  le_trans (hsmall k hk) hP9
 have mem {k:ℕ}
   (hk:k=i0\/k=i1\/k=i2\/k=i3\/k=i4\/k=i5\/k=i6 \/
    k=i7\/k=i8\/k=i9) :
   k∈[i0,i1,i2,i3,i4,i5,i6,i7,i8,i9]:=by
  simpa [List.mem_cons,List.mem_nil_iff,or_false] using hk
 have b0:i0<=p.length:=bd i0 (mem (Or.inl rfl))
 have b1:i1<=p.length:=bd i1 (mem (Or.inr (Or.inl rfl)))
 have b2:i2<=p.length:=bd i2 (mem (Or.inr (Or.inr (Or.inl rfl))))
 have b3:i3<=p.length:=bd i3 (mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
 have b4:i4<=p.length:=bd i4 (mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
 have b5:i5<=p.length:=bd i5 (mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
 have b6:i6<=p.length :=
  bd i6 (mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
 have b7:i7<=p.length :=
  bd i7 (mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
 have b8:i8<=p.length :=
  bd i8 (mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
 have b9:i9<=p.length :=
  bd i9 (mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
 obtain ⟨pre,hpre,hlen,hsup⟩ :=
  spine_of_nine p hp i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
   e01 e12 e23 e34 e45 e56 e67 e78 e89 hidx
 have hidxlt:∀ i∈[i0,i1,i2,i3,i4,i5,i6,i7,i8],i< i9:=by simpa [hi9] using hlt
 have hlenk:pre.length=i9:=by simpa [hi9] using hlen
 have hklen:i9<=p.length:=by simpa [hi9] using hP9
 have hsupk:pre.support=List.map p.getVert ([i0,i1,i2,i3,i4,i5,i6,i7,i8] ++ [i9]):=by simpa using hsup
 have hon:∀ x,G.Adj (p.getVert i0) x->x∈p.support:=by
  intro x hx
  by_contra hnin
  exact false_off_of_spine p hp hmax [i0,i1,i2,i3,i4,i5,i6,i7,i8] i9
   hidxlt hklen pre hpre hsupk hlenk hx.symm hnin
 have hsub:nbh G (p.getVert i0)⊆({p.getVert a,p.getVert b}:Finset V):=by
  intro x hx
  have hxadj:G.Adj (p.getVert i0) x:=(mNb G _ x).mp hx
  obtain ⟨j,hj,hjle⟩:=(Walk.mem_support_iff_exists_getVert).mp (hon x hxadj)
  have hje:j<=9:=by
   by_contra hge
   exact false_far_of_spine p hp [i0,i1,i2,i3,i4,i5,i6,i7,i8] i9
    hidxlt hklen pre hpre hsupk hlenk j (by omega) hjle (by omega:10<=j)
    (hj.symm▸hxadj).symm hshort
  by_cases hjt:j=i0
  · exact (hxadj.ne (by simpa [hjt] using hj)).elim
  by_cases hja:j=a
  · subst hja
    exact Finset.mem_insert.mpr (Or.inl hj.symm)
  by_cases hjb:j=b
  · subst hjb
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
  · exact (hneg j hje hjt hja hjb (hj.symm▸hxadj)).elim
 exact fewN (hmin.trans (G.minDegree_le_degree _)) hsub
private lemma neg_one
  {V:Type} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (t a b k:ℕ)
  (c:(¬ G.Adj (p.getVert t) (p.getVert k))\/k=t\/k=a\/k=b)
  (ht:k≠t) (ha:k≠a) (hb:k≠b)
  (hedge:G.Adj (p.getVert t) (p.getVert k)):False:=by
 rcases c with hn|hk|hk|hk
 · exact hn hedge
 · exact ht hk
 · exact ha hk
 · exact hb hk
private lemma neg_assemble
  {V:Type} {G:SimpleGraph V} {u v:V}
  (p:G.Walk u v) (t a b:ℕ)
  (c0:(¬ G.Adj (p.getVert t) (p.getVert 0))\/0=t\/0=a\/0=b)
  (c1:(¬ G.Adj (p.getVert t) (p.getVert 1))\/1=t\/1=a\/1=b)
  (c2:(¬ G.Adj (p.getVert t) (p.getVert 2))\/2=t\/2=a\/2=b)
  (c3:(¬ G.Adj (p.getVert t) (p.getVert 3))\/3=t\/3=a\/3=b)
  (c4:(¬ G.Adj (p.getVert t) (p.getVert 4))\/4=t\/4=a\/4=b)
  (c5:(¬ G.Adj (p.getVert t) (p.getVert 5))\/5=t\/5=a\/5=b)
  (c6:(¬ G.Adj (p.getVert t) (p.getVert 6))\/6=t\/6=a\/6=b)
  (c7:(¬ G.Adj (p.getVert t) (p.getVert 7))\/7=t\/7=a\/7=b)
  (c8:(¬ G.Adj (p.getVert t) (p.getVert 8))\/8=t\/8=a\/8=b)
  (c9:(¬ G.Adj (p.getVert t) (p.getVert 9))\/9=t\/9=a\/9=b) :
  ∀ j,j<=9->j≠t->j≠a->j≠b->¬ G.Adj (p.getVert t) (p.getVert j):=by
 intro j hj ht ha hb hedge
 have hjc:j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7 \/
   j=8\/j=9:=by omega
 rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact neg_one p t a b 0 c0 ht ha hb hedge
 · exact neg_one p t a b 1 c1 ht ha hb hedge
 · exact neg_one p t a b 2 c2 ht ha hb hedge
 · exact neg_one p t a b 3 c3 ht ha hb hedge
 · exact neg_one p t a b 4 c4 ht ha hb hedge
 · exact neg_one p t a b 5 c5 ht ha hb hedge
 · exact neg_one p t a b 6 c6 ht ha hb hedge
 · exact neg_one p t a b 7 c7 ht ha hb hedge
 · exact neg_one p t a b 8 c8 ht ha hb hedge
 · exact neg_one p t a b 9 c9 ht ha hb hedge
set_option maxHeartbeats 8000000 in
theorem cyc10
  {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
  (hmin:3<=G.minDegree)
  (hshort:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=10) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 classical
 haveI:DecidableEq V:=Classical.typeDecidableEq V
 have hne:Nonempty V:=by
  by_contra hempty
  have:IsEmpty V:=not_nonempty_iff.mp hempty
  have:Subsingleton V:=⟨fun u=>isEmptyElim u⟩
  have:G.minDegree=0:=G.minDegree_of_subsingleton
  omega
 obtain ⟨u,v,p,hp,hmax⟩ :=
  Walk.exists_isPath_forall_isPath_length_le_length G
 by_cases hN:p.length<=7
 · have h8:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=8:=by
     intro w c hc
     have hpath:c.dropLast.IsPath:=hc.isPath_dropLast
     have hlen:c.dropLast.length=c.length-1:=Walk.length_dropLast c
     have:=hmax _ _ c.dropLast hpath
     omega
   exact cyc8n G hmin h8
 · have hN8:8<=p.length:=by omega
   have hon:∀ x,G.Adj u x->x∈p.support:=by
    intro x hx
    by_contra hnin
    have hq:(Walk.cons hx.symm p).IsPath:=hp.cons hnin (h:=hx.symm)
    have hlonger:p.length<(Walk.cons hx.symm p).length:=by simp
    exact (hmax x v _ hq).not_gt hlonger
   have hdeg_u:3<=G.degree u:=hmin.trans (G.minDegree_le_degree u)
   have hcard:3<=(nbh G u).card:=by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg_u
   obtain ⟨n1,hn1⟩:=Finset.card_pos.mp (by omega:0<(nbh G u).card)
   have hx1:G.Adj u n1:=(mNb G u n1).mp hn1
   let s:Finset ℕ :=
    (Finset.range (p.length+1)).filter fun n=>1<=n/\G.Adj u (p.getVert n)
   have hsne:s.Nonempty:=by
    have hxmem:n1∈p.support:=hon n1 hx1
    obtain ⟨n,hn,hle⟩:=(Walk.mem_support_iff_exists_getVert).mp hxmem
    have hn1le:1<=n:=by
     by_contra h0
     have hn0:n=0:=by omega
     apply hx1.ne
     simpa [hn0,Walk.getVert_zero] using hn
    refine ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn1le,?_⟩⟩
    simpa [hn] using hx1
   let b:ℕ:=s.max' hsne
   have hb_mem:b∈s:=s.max'_mem hsne
   have hb_le_len:b<=p.length:=by
    have:b<p.length+1:=Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
    omega
   have idx {x:V} (hx:G.Adj u x):∃ n,1<=n/\n<=b/\p.getVert n=x:=by
    have hxmem:x∈p.support:=hon x hx
    obtain ⟨n,hn,hle⟩:=(Walk.mem_support_iff_exists_getVert).mp hxmem
    have hn1le:1<=n:=by
     by_contra h0
     have hn0:n=0:=by omega
     apply hx.ne
     simpa [hn0,Walk.getVert_zero] using hn
    have hns:n∈s :=
     Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn1le,by simpa [hn] using hx⟩
    exact ⟨n,hn1le,s.le_max' n hns,hn⟩
   have hb_ge:3<=b:=by
    by_contra hlt
    have hb2:b<=2:=by omega
    have hsub:nbh G u⊆({p.getVert 1,p.getVert 2}:Finset V):=by
     intro t ht
     have htadj:G.Adj u t:=(mNb G u t).mp ht
     obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
     have hn2:n=1\/n=2:=by omega
     rcases hn2 with rfl|rfl
     · exact Finset.mem_insert.mpr (Or.inl hn.symm)
     · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
    exact fewN hdeg_u hsub
   have hback:G.Adj (p.getVert b) u:=(Finset.mem_filter.mp hb_mem).2.2.symm
   have htake:(p.take b).IsPath:=hp.take b
   have htake_len:(p.take b).length=b:=by simp [Walk.take_length,hb_le_len]
   have hcB:((p.take b).append (Walk.cons hback Walk.nil)).IsCycle :=
    isCycle_of_path_edge (p.take b) htake hback (by rw [htake_len]; omega)
   have hBlen:((p.take b).append (Walk.cons hback Walk.nil)).length=b+1:=by simp [Walk.length_append,Walk.length_cons,Walk.length_nil,htake_len]
   have hb_le9:b<=9:=by
    have:=hshort _ _ hcB
    omega
   have hadj1:G.Adj u (p.getVert 1):=by simpa [Walk.getVert_zero] using p.adj_getVert_succ (i:=0) (by omega)
   have adjS {i:ℕ} (hi:i<p.length):G.Adj (p.getVert i) (p.getVert (i+1)) :=
    p.adj_getVert_succ (i:=i) hi
   have vert_ne {i j:ℕ} (hi:i<=p.length) (hj:j<=p.length) (hij:i≠j) :
     p.getVert i≠p.getVert j:=by
    intro h
    exact hij (hp.getVert_injOn hi hj h)
   have vert_ne_u {i:ℕ} (hi:i<=p.length) (h0:i≠0):p.getVert i≠u:=by
    intro h
    have heq:p.getVert i=p.getVert 0:=h.trans p.getVert_zero.symm
    exact h0 (hp.getVert_injOn hi (Nat.zero_le _) heq)
   have cyc4 {a b c d:V} (h1:G.Adj a b) (h2:G.Adj b c) (h3:G.Adj c d)
     (h4:G.Adj d a) (hac:a≠c) (hbd:b≠d) :
     ∃ (k:ℕ) (w:V) (c:G.Walk w w),2<=k/\c.IsCycle/\c.length=2^k:=by
    obtain ⟨w,c,hc,hlen⟩:=e4 h1 h2 h3 h4 hac hbd
    exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
   by_cases hdiff2 :
     ∃ i,i+2<=p.length/\G.Adj u (p.getVert i)/\G.Adj u (p.getVert (i+2))
   · obtain ⟨i,hi,hai,hai2⟩:=hdiff2
     have e1:G.Adj (p.getVert i) (p.getVert (i+1)):=adjS (by omega)
     have e2:G.Adj (p.getVert (i+1)) (p.getVert (i+2)):=by simpa [show (i+1)+1=i+2 by omega] using (adjS (by omega))
     exact cyc4 hai e1 e2 hai2.symm
      (vert_ne_u (i:=i+1) (by omega) (by omega)).symm
      (vert_ne (i:=i) (j:=i+2) (by omega) (by omega) (by omega))
   · by_cases hdiff6 :
       ∃ i,i+6<=p.length/\G.Adj u (p.getVert i)/\G.Adj u (p.getVert (i+6))
     · obtain ⟨i,hi,hai,hai6⟩:=hdiff6
       have hi0:1<= i:=by
        by_contra h0
        have:i=0:=by omega
        apply hai.ne
        simpa [this,Walk.getVert_zero] using rfl
       have htake_le:6<=(p.drop i).length:=by
        rw [Walk.drop_length]
        omega
       let raw0:=(p.drop i).take 6
       have hraw0:raw0.IsPath:=(hp.drop i).take 6
       have hraw_len:raw0.length=6:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
       have hend:(p.drop i).getVert 6=p.getVert (i+6):=by simp [Walk.drop_getVert]
       let raw:G.Walk (p.getVert i) (p.getVert (i+6)):=raw0.copy rfl hend
       have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
       have hu_raw:u∉raw.support:=by
        intro hmem
        have hmem':u∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
        obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
        have hm6:m<=6:=by
         have hm0:m<=6 ⊓ (p.drop i).length:=by simpa [raw0,Walk.take_length] using hmle
         exact le_trans hm0 (Nat.min_le_left _ _)
        have hmin:6 ⊓ m=m:=Nat.min_eq_right hm6
        have hget:p.getVert (i+m)=u:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin,Walk.getVert_zero] using hm
        exact vert_ne_u (i:=i+m) (by omega) (by omega) hget
       let wU:G.Walk (p.getVert i) u:=raw.concat hai6.symm
       have hwU:wU.IsPath:=hraw.concat hu_raw (h:=hai6.symm)
       have hlen7:wU.length=7:=by
        have hrawlen:raw.length=6:=by simpa [raw,Walk.length_copy] using hraw_len
        simp [wU,Walk.length_concat,hrawlen]
       exact cycle_from_span wU hwU hai (Or.inr hlen7)
     · have hno3:¬ G.Adj u (p.getVert 3):=by
         intro h3
         exact hdiff2 ⟨1,by omega,hadj1,by simpa [show (1+2)=3 by decide] using h3⟩
       have hno7:¬ G.Adj u (p.getVert 7):=by
        intro h7
        exact hdiff6 ⟨1,by omega,hadj1,by simpa [show (1+6)=7 by decide] using h7⟩
       have not_drop {k t:ℕ} (hk:k<=p.length) (ht:t<k) :
         p.getVert t∉(p.drop k).support:=by
        intro hmem
        obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
        have hidx:p.getVert (k+m)=p.getVert t:=by simpa [Walk.drop_getVert] using hm
        have hmN:k+m<=p.length:=by
         rw [Walk.drop_length] at hmle
         omega
        exact absurd hidx (vert_ne (i:=k+m) (j:=t) hmN (by omega) (by omega))
       have e12:G.Adj (p.getVert 1) (p.getVert 2):=adjS (i:=1) (by omega)
       have e23:G.Adj (p.getVert 2) (p.getVert 3):=adjS (i:=2) (by omega)
       have e34:G.Adj (p.getVert 3) (p.getVert 4):=adjS (i:=3) (by omega)
       have e45:G.Adj (p.getVert 4) (p.getVert 5):=adjS (i:=4) (by omega)
       have e56:G.Adj (p.getVert 5) (p.getVert 6):=adjS (i:=5) (by omega)
       have e67:G.Adj (p.getVert 6) (p.getVert 7):=adjS (i:=6) (by omega)
       have e (i:ℕ) (hi:i<p.length:=by omega) :
         G.Adj (p.getVert i) (p.getVert (i+1)) :=
        path_succ p i hi
       by_cases hb8:b<=8
       ·
        have hb_le:b<=8:=hb8
        by_cases h2:G.Adj u (p.getVert 2)
        · have hon1:∀ x,G.Adj (p.getVert 1) x->x∈p.support:=by
            intro x hx
            by_contra hnin
            have hd2:(p.drop 2).IsPath:=hp.drop 2
            have hu_d:u∉(p.drop 2).support:=by
             simpa [Walk.getVert_zero] using
              not_drop (k:=2) (t:=0) (by omega) (by decide:(0:ℕ)<2)
            let w0:G.Walk u v:=Walk.cons h2 (p.drop 2)
            have hw0:w0.IsPath:=hd2.cons hu_d (h:=h2)
            have hv1w:p.getVert 1∉w0.support:=by
             intro hmem
             simp only [w0,Walk.support_cons,List.mem_cons] at hmem
             rcases hmem with hmem|hmem
             · exact vert_ne_u (i:=1) (by omega) (by decide)
                (by simpa [Walk.getVert_zero] using hmem)
             · exact not_drop (k:=2) (t:=1) (by omega) (by decide:(1:ℕ)<2) hmem
            let w1:G.Walk (p.getVert 1) v:=Walk.cons hadj1.symm w0
            have hw1:w1.IsPath:=hw0.cons hv1w (h:=hadj1.symm)
            have hxw:x∉w1.support:=by
             intro hmem
             simp only [w1,w0,Walk.support_cons,List.mem_cons] at hmem
             rcases hmem with hmem|hmem|hmem
             · exact hnin (hmem.symm▸p.getVert_mem_support 1)
             · have h0:x=p.getVert 0:=by simpa [Walk.getVert_zero] using hmem
               exact hnin (h0.symm▸p.getVert_mem_support 0)
             · obtain ⟨m,hm,_⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
               have hget:x=p.getVert (2+m):=by simpa [Walk.drop_getVert] using hm.symm
               exact hnin (hget.symm▸p.getVert_mem_support (2+m))
            let wx:G.Walk x v:=Walk.cons hx.symm w1
            have hwx:wx.IsPath:=hw1.cons hxw (h:=hx.symm)
            have hlonger:p.length<wx.length:=by
             simp [wx,w1,w0,Walk.length_cons,Walk.drop_length]
             omega
            exact (hmax x v _ hwx).not_gt hlonger
          have far1 {j:ℕ} (hge:10<=j) (hjN:j<=p.length)
            (hedge:G.Adj (p.getVert 1) (p.getVert j)):False:=by
           have htake_le:j-2<=(p.drop 2).length:=by
            rw [Walk.drop_length]
            omega
           let raw0:=(p.drop 2).take (j-2)
           have hraw0:raw0.IsPath:=(hp.drop 2).take (j-2)
           have hraw_len:raw0.length=j-2:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
           have hend:(p.drop 2).getVert (j-2)=p.getVert j:=by
            rw [Walk.drop_getVert]
            exact congr_arg p.getVert (by omega)
           let raw:G.Walk (p.getVert 2) (p.getVert j):=raw0.copy rfl hend
           have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
           have not_raw {t:ℕ} (ht:t<2):p.getVert t∉raw.support:=by
            intro hmem
            have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
            obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
            have hm2:m<=j-2:=by
             have hm0:m<=(j-2) ⊓ (p.drop 2).length:=by simpa [raw0,Walk.take_length] using hmle
             exact le_trans hm0 (Nat.min_le_left _ _)
            have hmin:(j-2) ⊓ m=m:=Nat.min_eq_right hm2
            have hget:p.getVert (2+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
            exact absurd hget
             (vert_ne (i:=2+m) (j:=t) (by omega) (by omega) (by omega))
           have hu_raw:u∉raw.support:=by
            intro hmem
            exact not_raw (t:=0) (by decide)
             (by simpa [Walk.getVert_zero] using hmem)
           let w0:G.Walk u (p.getVert j):=Walk.cons h2 raw
           have hw0:w0.IsPath:=hraw.cons hu_raw (h:=h2)
           have hv1w:p.getVert 1∉w0.support:=by
            intro hmem
            simp only [w0,Walk.support_cons,List.mem_cons] at hmem
            rcases hmem with hmem|hmem
            · exact vert_ne_u (i:=1) (by omega) (by decide)
               (by simpa [Walk.getVert_zero] using hmem)
            · exact not_raw (t:=1) (by decide) hmem
           let w1:G.Walk (p.getVert 1) (p.getVert j):=Walk.cons hadj1.symm w0
           have hw1:w1.IsPath:=hw0.cons hv1w (h:=hadj1.symm)
           have hlenw:10<=w1.length:=by
            have hrawlen:raw.length=j-2:=by simpa [raw,Walk.length_copy] using hraw_len
            simp [w1,w0,Walk.length_cons,hrawlen]
            omega
           exact false_of_path_back_ge_ten w1 hw1 hedge.symm hlenw hshort
          have eight18 (hedge:G.Adj (p.getVert 8) (p.getVert 1)) :
            ∃ (k:ℕ) (w:V) (c:G.Walk w w),
             2<=k/\c.IsCycle/\c.length=2^k:=by
           have htake_le:7<=(p.drop 1).length:=by
            rw [Walk.drop_length]
            omega
           let raw0:=(p.drop 1).take 7
           have hraw0:raw0.IsPath:=(hp.drop 1).take 7
           have hraw_len:raw0.length=7:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
           have hend:(p.drop 1).getVert 7=p.getVert 8:=by simp [Walk.drop_getVert]
           let raw:G.Walk (p.getVert 1) (p.getVert 8):=raw0.copy rfl hend
           have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
           have hlen:raw.length=7:=by simpa [raw,Walk.length_copy] using hraw_len
           exact cycle_from_span raw hraw hedge (Or.inr hlen)
          have c8_17 (hedge:G.Adj (p.getVert 7) (p.getVert 1)) :
            ∃ (k:ℕ) (w:V) (c:G.Walk w w),
             2<=k/\c.IsCycle/\c.length=2^k:=by
           have htake_le:5<=(p.drop 2).length:=by
            rw [Walk.drop_length]
            omega
           let raw0:=(p.drop 2).take 5
           have hraw0:raw0.IsPath:=(hp.drop 2).take 5
           have hraw_len:raw0.length=5:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
           have hend:(p.drop 2).getVert 5=p.getVert 7:=by simp [Walk.drop_getVert]
           let raw:G.Walk (p.getVert 2) (p.getVert 7):=raw0.copy rfl hend
           have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
           have not_raw {t:ℕ} (ht:t<2):p.getVert t∉raw.support:=by
            intro hmem
            have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
            obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
            have hm2:m<=5:=by
             have hm0:m<=5 ⊓ (p.drop 2).length:=by simpa [raw0,Walk.take_length] using hmle
             exact le_trans hm0 (Nat.min_le_left _ _)
            have hmin:5 ⊓ m=m:=Nat.min_eq_right hm2
            have hget:p.getVert (2+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
            exact absurd hget
             (vert_ne (i:=2+m) (j:=t) (by omega) (by omega) (by omega))
           have hu_raw:u∉raw.support:=by
            intro hmem
            exact not_raw (t:=0) (by decide)
             (by simpa [Walk.getVert_zero] using hmem)
           let w0:G.Walk u (p.getVert 7):=Walk.cons h2 raw
           have hw0:w0.IsPath:=hraw.cons hu_raw (h:=h2)
           have hv1w:p.getVert 1∉w0.support:=by
            intro hmem
            simp only [w0,Walk.support_cons,List.mem_cons] at hmem
            rcases hmem with hmem|hmem
            · exact vert_ne_u (i:=1) (by omega) (by decide)
               (by simpa [Walk.getVert_zero] using hmem)
            · exact not_raw (t:=1) (by decide) hmem
           let w1:G.Walk (p.getVert 1) (p.getVert 7):=Walk.cons hadj1.symm w0
           have hw1:w1.IsPath:=hw0.cons hv1w (h:=hadj1.symm)
           have hlenw:w1.length=7:=by
            have hrawlen:raw.length=5:=by simpa [raw,Walk.length_copy] using hraw_len
            simp [w1,w0,Walk.length_cons,hrawlen]
           exact cycle_from_span w1 hw1 hedge (Or.inr hlenw)
          have close1
            (h13:¬ G.Adj (p.getVert 1) (p.getVert 3))
            (h14:¬ G.Adj (p.getVert 1) (p.getVert 4))
            (h15:¬ G.Adj (p.getVert 1) (p.getVert 5))
            (h16:¬ G.Adj (p.getVert 1) (p.getVert 6))
            (h17:¬ G.Adj (p.getVert 1) (p.getVert 7))
            (h18:¬ G.Adj (p.getVert 1) (p.getVert 8))
            (hno9:9<=p.length->¬ G.Adj (p.getVert 1) (p.getVert 9)):False:=by
           have hsub:nbh G (p.getVert 1)⊆({u,p.getVert 2}:Finset V):=by
            intro x hx
            have hxadj:G.Adj (p.getVert 1) x:=(mNb G _ x).mp hx
            obtain ⟨j,hj,hjle⟩ :=
             (Walk.mem_support_iff_exists_getVert).mp (hon1 x hxadj)
            have hjne:j≠1:=by
             intro hjeq
             apply hxadj.ne
             simpa [hjeq] using hj
            have hjTop:j<=9:=by
             by_contra hge
             exact far1 (by omega) hjle (hj.symm▸hxadj)
            by_cases qje:j=9
            · exact (hno9 (by omega) (by simpa [qje] using ((hj.symm▸hxadj):G.Adj _ (p.getVert j)))).elim
            ·
             have hj8:j<=8:=by omega
             have hjc:j=0\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7\/j=8:=by omega
             rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
             · exact Finset.mem_insert.mpr
                (Or.inl (by simpa [Walk.getVert_zero] using hj.symm))
             · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
             · exact (h13 (hj.symm▸hxadj)).elim
             · exact (h14 (hj.symm▸hxadj)).elim
             · exact (h15 (hj.symm▸hxadj)).elim
             · exact (h16 (hj.symm▸hxadj)).elim
             · exact (h17 (hj.symm▸hxadj)).elim
             · exact (h18 (hj.symm▸hxadj)).elim
           exact fewN
            (hmin.trans (G.minDegree_le_degree _)) hsub
          by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
          · exact cyc4 hadj1 h13 e23.symm h2.symm
             (vert_ne_u (i:=3) (by omega) (by decide)).symm
             (vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide))
          · by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
            · exact cyc4 e12 e23 e34 h14.symm
               (vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide))
               (vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide))
            · by_cases h17:G.Adj (p.getVert 1) (p.getVert 7)
              · exact c8_17 h17.symm
              · by_cases h18:G.Adj (p.getVert 1) (p.getVert 8)
                · exact eight18 h18.symm
                · by_cases h5:G.Adj u (p.getVert 5)
                  · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
                    · exact cyc4 e12 h2.symm h5 h15.symm
                       (vert_ne_u (i:=1) (by omega) (by decide))
                       (vert_ne (i:=2) (j:=5) (by omega) (by omega) (by decide))
                    · by_cases h16:G.Adj (p.getVert 1) (p.getVert 6)
                      · exact cyc4 hadj1.symm h5 e56 h16.symm
                         (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                         (vert_ne_u (i:=6) (by omega) (by decide)).symm
                      ·
                       by_cases qk:9<=p.length/\G.Adj (p.getVert 1) (p.getVert 9)
                       ·
                        obtain ⟨hP9,hedge⟩:=qk
                        exact p8 p hp 0 2 1 9 8 7 6 5 (by simpa [Walk.getVert_zero] using h2) ((e 1).symm) (hedge) ((e 8).symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) (by simpa [Walk.getVert_zero] using (h5).symm)
                       ·
                        have hno9:9<=p.length->¬ G.Adj (p.getVert 1) (p.getVert 9):=by
                         intro hlen qh
                         exact qk ⟨hlen,qh⟩
                        exact (close1 h13 h14 h15 h16 h17 h18 hno9).elim
                  · by_cases h6:G.Adj u (p.getVert 6)
                    · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
                      · exact cyc4 hadj1.symm h6 e56.symm h15.symm
                         (vert_ne (i:=1) (j:=6) (by omega) (by omega) (by decide))
                         (vert_ne_u (i:=5) (by omega) (by decide)).symm
                      · by_cases h16:G.Adj (p.getVert 1) (p.getVert 6)
                        · exact cyc4 e12 h2.symm h6 h16.symm
                           (vert_ne_u (i:=1) (by omega) (by decide))
                           (vert_ne (i:=2) (j:=6) (by omega) (by omega) (by decide))
                        ·
                         by_cases qk:9<=p.length/\G.Adj (p.getVert 1) (p.getVert 9)
                         ·
                          obtain ⟨hP9,hedge⟩:=qk
                          by_cases q8_0:G.Adj (p.getVert 8) (p.getVert 0)
                          · exact p4 p hp 0 1 9 8 (e 0) (hedge) ((e 8).symm) ((q8_0.symm).symm)
                          ·
                           by_cases q8_1:G.Adj (p.getVert 8) (p.getVert 1)
                           · exact p8 p hp 1 2 3 4 5 6 7 8 (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) ((q8_1.symm).symm)
                           ·
                            by_cases q8_2:G.Adj (p.getVert 8) (p.getVert 2)
                            · exact p4 p hp 1 2 8 9 (e 1) (q8_2.symm) (e 8) (hedge.symm)
                            ·
                             by_cases q8_3:G.Adj (p.getVert 8) (p.getVert 3)
                             · exact p8 p hp 0 1 9 8 3 4 5 6 (e 0) (hedge) ((e 8).symm) ((q8_3.symm).symm) (e 3) (e 4) (e 5) (by simpa [Walk.getVert_zero] using (h6).symm)
                             ·
                              by_cases q8_4:G.Adj (p.getVert 8) (p.getVert 4)
                              · exact p8 p hp 0 1 2 3 4 8 7 6 (e 0) (e 1) (e 2) (e 3) (q8_4.symm) ((e 7).symm) ((e 6).symm) (by simpa [Walk.getVert_zero] using (h6).symm)
                              ·
                               by_cases q8_5:G.Adj (p.getVert 8) (p.getVert 5)
                               · exact p4 p hp 5 6 7 8 (e 5) (e 6) (e 7) ((q8_5.symm).symm)
                               ·
                                by_cases q8_6:G.Adj (p.getVert 8) (p.getVert 6)
                                · exact p8 p hp 1 2 3 4 5 6 8 9 (e 1) (e 2) (e 3) (e 4) (e 5) (q8_6.symm) (e 8) (hedge.symm)
                                ·
                                 have hneg:=neg_assemble p 8 7 9 (Or.inl q8_0) (Or.inl q8_1) (Or.inl q8_2) (Or.inl q8_3) (Or.inl q8_4) (Or.inl q8_5) (Or.inl q8_6) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
                                 exact (degH p hp hmax hmin hshort hP9 7 9 8 7 6 5 4 3 2 0 1 9 ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) (by simpa [Walk.getVert_zero] using (h2).symm) (e 0) (hedge) hneg).elim
                         ·
                          have hno9:9<=p.length->¬ G.Adj (p.getVert 1) (p.getVert 9):=by
                           intro hlen qh
                           exact qk ⟨hlen,qh⟩
                          exact (close1 h13 h14 h15 h16 h17 h18 hno9).elim
                    · have hno4:¬ G.Adj u (p.getVert 4):=by
                        intro h4
                        exact hdiff2 ⟨2,by omega,h2,
                         by simpa [show (2+2)=4 by decide] using h4⟩
                      have hno8:¬ G.Adj u (p.getVert 8):=by
                       intro h8
                       exact hdiff6 ⟨2,by omega,h2,
                        by simpa [show (2+6)=8 by decide] using h8⟩
                      have hsub:nbh G u⊆({p.getVert 1,p.getVert 2}:Finset V):=by
                       intro t ht
                       have htadj:G.Adj u t:=(mNb G u t).mp ht
                       obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
                       have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
                       have hne3:n≠3:=by
                        intro h
                        exact hno3 (h▸htadj')
                       have hne4:n≠4:=by
                        intro h
                        exact hno4 (h▸htadj')
                       have hne5:n≠5:=by
                        intro h
                        exact h5 (h▸htadj')
                       have hne6:n≠6:=by
                        intro h
                        exact h6 (h▸htadj')
                       have hne7:n≠7:=by
                        intro h
                        exact hno7 (h▸htadj')
                       have hne8:n≠8:=by
                        intro h
                        exact hno8 (h▸htadj')
                       have hn12:n=1\/n=2:=by omega
                       rcases hn12 with rfl|rfl
                       · exact Finset.mem_insert.mpr (Or.inl hn.symm)
                       · exact Finset.mem_insert.mpr
                          (Or.inr (Finset.mem_singleton.mpr hn.symm))
                      exact (fewN hdeg_u hsub).elim
        · have e78:G.Adj (p.getVert 7) (p.getVert 8):=adjS (i:=7) (by omega)
          have path_of_idx (l:List ℕ) (hl:l.Nodup:=by decide)
            (hbound:∀ i∈l,i<=8:=by decide):(List.map p.getVert l).Nodup :=
           List.Nodup.map_on
            (fun a ha b hb heq =>
             hp.getVert_injOn (le_trans (hbound a ha) hN8) (le_trans (hbound b hb) hN8) heq)
            hl
          have eight18 (hedge:G.Adj (p.getVert 8) (p.getVert 1)) :
            ∃ (k:ℕ) (w:V) (c:G.Walk w w),
             2<=k/\c.IsCycle/\c.length=2^k:=by
           have htake_le:7<=(p.drop 1).length:=by
            rw [Walk.drop_length]
            omega
           let raw0:=(p.drop 1).take 7
           have hraw0:raw0.IsPath:=(hp.drop 1).take 7
           have hraw_len:raw0.length=7:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
           have hend:(p.drop 1).getVert 7=p.getVert 8:=by simp [Walk.drop_getVert]
           let raw:G.Walk (p.getVert 1) (p.getVert 8):=raw0.copy rfl hend
           have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
           have hlen:raw.length=7:=by simpa [raw,Walk.length_copy] using hraw_len
           exact cycle_from_span raw hraw hedge (Or.inr hlen)
          by_cases h4:G.Adj u (p.getVert 4)
          · have hno6:¬ G.Adj u (p.getVert 6):=by
              intro h
              exact hdiff2 ⟨4,by omega,h4,by simpa [show (4+2)=6 by decide] using h⟩
            by_cases h5:G.Adj u (p.getVert 5)
            · have hon1:∀ x,G.Adj (p.getVert 1) x->x∈p.support:=by
                intro x hx
                by_contra hnin
                let d5:=p.drop 5
                have hd5:d5.IsPath:=hp.drop 5
                have early {t:ℕ} (ht:t<5):p.getVert t∉d5.support :=
                 not_drop (k:=5) (by omega) ht
                have hu:u∉d5.support:=by simpa [Walk.getVert_zero] using early (t:=0) (by decide:(0:ℕ)<5)
                let wU:G.Walk u v:=Walk.cons h5 d5
                have hwU:wU.IsPath:=hd5.cons hu (h:=h5)
                have hv4:p.getVert 4∉wU.support:=by
                 intro hmem
                 simp only [wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem
                 · exact vert_ne_u (i:=4) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=4) (by decide) hmem
                let w4:G.Walk (p.getVert 4) v:=Walk.cons h4.symm wU
                have hw4:w4.IsPath:=hwU.cons hv4 (h:=h4.symm)
                have hv3:p.getVert 3∉w4.support:=by
                 intro hmem
                 simp only [w4,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem
                 · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=3) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=3) (by decide) hmem
                let w3:G.Walk (p.getVert 3) v:=Walk.cons e34 w4
                have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
                have hv2:p.getVert 2∉w3.support:=by
                 intro hmem
                 simp only [w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem
                 · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=2) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=2) (by decide) hmem
                let w2:G.Walk (p.getVert 2) v:=Walk.cons e23 w3
                have hw2:w2.IsPath:=hw3.cons hv2 (h:=e23)
                have hv1:p.getVert 1∉w2.support:=by
                 intro hmem
                 simp only [w2,w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem|hmem
                 · exact vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
                 · exact vert_ne_u (i:=1) (by omega) (by decide)
                    (by simpa [Walk.getVert_zero] using hmem)
                 · exact early (t:=1) (by decide) hmem
                let w1:G.Walk (p.getVert 1) v:=Walk.cons e12 w2
                have hw1:w1.IsPath:=hw2.cons hv1 (h:=e12)
                have hxw:x∉w1.support:=by
                 intro hmem
                 simp only [w1,w2,w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
                 rcases hmem with hmem|hmem|hmem|hmem|hmem|hmem
                 · exact hnin (hmem.symm▸p.getVert_mem_support 1)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 2)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 3)
                 · exact hnin (hmem.symm▸p.getVert_mem_support 4)
                 · have h0:x=p.getVert 0:=by simpa [Walk.getVert_zero] using hmem
                   exact hnin (h0.symm▸p.getVert_mem_support 0)
                 · obtain ⟨m,hm,_⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem
                   have hget:x=p.getVert (5+m):=by simpa [d5,Walk.drop_getVert] using hm.symm
                   exact hnin (hget.symm▸p.getVert_mem_support (5+m))
                let wx:G.Walk x v:=Walk.cons hx.symm w1
                have hwx:wx.IsPath:=hw1.cons hxw (h:=hx.symm)
                have hlonger:p.length<wx.length:=by
                 simp [wx,w1,w2,w3,w4,wU,d5,Walk.length_cons,Walk.drop_length]
                 omega
                exact (hmax x v _ hwx).not_gt hlonger
              have build1 {j:ℕ} (hjK:5<=j) (hjN:j<=p.length) :
                ∃ w:G.Walk (p.getVert 1) (p.getVert j),w.IsPath/\w.length=j:=by
               have htake_le:j-5<=(p.drop 5).length:=by
                rw [Walk.drop_length]
                omega
               let raw0:=(p.drop 5).take (j-5)
               have hraw0:raw0.IsPath:=(hp.drop 5).take (j-5)
               have hraw_len:raw0.length=j-5:=by rw [Walk.take_length,Nat.min_eq_left htake_le]
               have hend:(p.drop 5).getVert (j-5)=p.getVert j:=by
                rw [Walk.drop_getVert]
                exact congr_arg p.getVert (by omega)
               let raw:G.Walk (p.getVert 5) (p.getVert j):=raw0.copy rfl hend
               have hraw:raw.IsPath:=by simpa [raw,Walk.isPath_def,Walk.support_copy] using hraw0
               have not_raw {t:ℕ} (ht:t<5):p.getVert t∉raw.support:=by
                intro hmem
                have hmem':p.getVert t∈raw0.support:=by simpa [raw,Walk.support_copy] using hmem
                obtain ⟨m,hm,hmle⟩:=(Walk.mem_support_iff_exists_getVert).mp hmem'
                have hm5:m<=j-5:=by
                 have hm0:m<=(j-5) ⊓ (p.drop 5).length:=by simpa [raw0,Walk.take_length] using hmle
                 exact le_trans hm0 (Nat.min_le_left _ _)
                have hmin:(j-5) ⊓ m=m:=Nat.min_eq_right hm5
                have hget:p.getVert (5+m)=p.getVert t:=by simpa [raw0,Walk.take_getVert,Walk.drop_getVert,hmin] using hm
                exact absurd hget
                 (vert_ne (i:=5+m) (j:=t) (by omega) (by omega) (by omega))
               have hu_raw:u∉raw.support:=by
                intro hmem
                exact not_raw (t:=0) (by decide)
                 (by simpa [Walk.getVert_zero] using hmem)
               let wU:G.Walk u (p.getVert j):=Walk.cons h5 raw
               have hwU:wU.IsPath:=hraw.cons hu_raw (h:=h5)
               have hv4:p.getVert 4∉wU.support:=by
                intro hmem
                simp only [wU,Walk.support_cons,List.mem_cons] at hmem
                rcases hmem with hmem|hmem
                · exact vert_ne_u (i:=4) (by omega) (by decide)
                   (by simpa [Walk.getVert_zero] using hmem)
                · exact not_raw (t:=4) (by decide) hmem
               let w4:G.Walk (p.getVert 4) (p.getVert j):=Walk.cons h4.symm wU
               have hw4:w4.IsPath:=hwU.cons hv4 (h:=h4.symm)
               have hv3:p.getVert 3∉w4.support:=by
                intro hmem
                simp only [w4,wU,Walk.support_cons,List.mem_cons] at hmem
                rcases hmem with hmem|hmem|hmem
                · exact vert_ne (i:=3) (j:=4) (by omega) (by omega) (by decide) hmem
                · exact vert_ne_u (i:=3) (by omega) (by decide)
                   (by simpa [Walk.getVert_zero] using hmem)
                · exact not_raw (t:=3) (by decide) hmem
               let w3:G.Walk (p.getVert 3) (p.getVert j):=Walk.cons e34 w4
               have hw3:w3.IsPath:=hw4.cons hv3 (h:=e34)
               have hv2:p.getVert 2∉w3.support:=by
                intro hmem
                simp only [w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
                rcases hmem with hmem|hmem|hmem|hmem
                · exact vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide) hmem
                · exact vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide) hmem
                · exact vert_ne_u (i:=2) (by omega) (by decide)
                   (by simpa [Walk.getVert_zero] using hmem)
                · exact not_raw (t:=2) (by decide) hmem
               let w2:G.Walk (p.getVert 2) (p.getVert j):=Walk.cons e23 w3
               have hw2:w2.IsPath:=hw3.cons hv2 (h:=e23)
               have hv1:p.getVert 1∉w2.support:=by
                intro hmem
                simp only [w2,w3,w4,wU,Walk.support_cons,List.mem_cons] at hmem
                rcases hmem with hmem|hmem|hmem|hmem|hmem
                · exact vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide) hmem
                · exact vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide) hmem
                · exact vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide) hmem
                · exact vert_ne_u (i:=1) (by omega) (by decide)
                   (by simpa [Walk.getVert_zero] using hmem)
                · exact not_raw (t:=1) (by decide) hmem
               let w1:G.Walk (p.getVert 1) (p.getVert j):=Walk.cons e12 w2
               have hw1:w1.IsPath:=hw2.cons hv1 (h:=e12)
               have hrawlen:raw.length=j-5:=by simpa [raw,Walk.length_copy] using hraw_len
               have hlenw:w1.length=j:=by
                simp [w1,w2,w3,w4,wU,Walk.length_cons,hrawlen]
                omega
               exact ⟨w1,hw1,hlenw⟩
              have far1 {j:ℕ} (hge:10<=j) (hjN:j<=p.length)
                (hedge:G.Adj (p.getVert 1) (p.getVert j)):False:=by
               obtain ⟨w,hw,hlen⟩:=build1 (by omega) hjN
               exact false_of_path_back_ge_ten w hw hedge.symm (by omega) hshort
              by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
              · exact cyc4 hadj1 h13 e34 h4.symm
                 (vert_ne_u (i:=3) (by omega) (by decide)).symm
                 (vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide))
              · by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
                · exact cyc4 e12 e23 e34 h14.symm
                   (vert_ne (i:=1) (j:=3) (by omega) (by omega) (by decide))
                   (vert_ne (i:=2) (j:=4) (by omega) (by omega) (by decide))
                · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
                  · exact cyc4 hadj1.symm h4 e45 h15.symm
                     (vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide))
                     (vert_ne_u (i:=5) (by omega) (by decide)).symm
                  · by_cases h16:G.Adj (p.getVert 1) (p.getVert 6)
                    · exact cyc4 hadj1.symm h5 e56 h16.symm
                       (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                       (vert_ne_u (i:=6) (by omega) (by decide)).symm
                    · by_cases h17:G.Adj (p.getVert 1) (p.getVert 7)
                      · obtain ⟨w,hw,hlen⟩:=build1 (by decide:(5:ℕ)<=7) (by omega)
                        exact cycle_from_span w hw h17.symm (Or.inr hlen)
                      · by_cases h18:G.Adj (p.getVert 1) (p.getVert 8)
                        · exact eight18 h18.symm
                        ·
                         by_cases qk:9<=p.length/\G.Adj (p.getVert 1) (p.getVert 9)
                         ·
                          obtain ⟨hP9,hedge⟩:=qk
                          exact p8 p hp 0 1 9 8 7 6 5 4 (e 0) (hedge) ((e 8).symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) (by simpa [Walk.getVert_zero] using (h4).symm)
                         ·
                          have hno9:9<=p.length->¬ G.Adj (p.getVert 1) (p.getVert 9):=by
                           intro hlen qh
                           exact qk ⟨hlen,qh⟩
                          have hsub:nbh G (p.getVert 1)⊆({u,p.getVert 2}:Finset V):=by
                            intro x hx
                            have hxadj:G.Adj (p.getVert 1) x:=(mNb G _ x).mp hx
                            obtain ⟨j,hj,hjle⟩ :=
                             (Walk.mem_support_iff_exists_getVert).mp (hon1 x hxadj)
                            have hjne:j≠1:=by
                             intro hjeq
                             apply hxadj.ne
                             simpa [hjeq] using hj
                            have hjTop:j<=9:=by
                             by_contra hge
                             exact far1 (by omega) hjle (hj.symm▸hxadj)
                            by_cases qje:j=9
                            · exact (hno9 (by omega) (by simpa [qje] using ((hj.symm▸hxadj):G.Adj _ (p.getVert j)))).elim
                            ·
                             have hj8:j<=8:=by omega
                             have hjc:j=0\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7\/j=8:=by omega
                             rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                             · exact Finset.mem_insert.mpr (Or.inl (by simpa [Walk.getVert_zero] using hj.symm))
                             · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
                             · exact (h13 (hj.symm▸hxadj)).elim
                             · exact (h14 (hj.symm▸hxadj)).elim
                             · exact (h15 (hj.symm▸hxadj)).elim
                             · exact (h16 (hj.symm▸hxadj)).elim
                             · exact (h17 (hj.symm▸hxadj)).elim
                             · exact (h18 (hj.symm▸hxadj)).elim
                          exact (fewN (hmin.trans (G.minDegree_le_degree _)) hsub).elim
            · by_cases h8:G.Adj u (p.getVert 8)
              · have honF:∀ x,G.Adj (p.getVert 3) x->x∈p.support:=by
                  intro x hx
                  by_contra hnin
                  let honF3:G.Walk u (p.getVert 4):=Walk.cons h4 Walk.nil
                  let honF2:G.Walk (p.getVert 1) (p.getVert 4):=Walk.cons hadj1.symm honF3
                  let honF1:G.Walk (p.getVert 2) (p.getVert 4):=Walk.cons e12.symm honF2
                  let honF0:G.Walk (p.getVert 3) (p.getVert 4):=Walk.cons e23.symm honF1
                  have honFsup:honF0.support=List.map p.getVert [3,2,1,0,4]:=by simp [honF0,honF1,honF2,honF3,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                  have honFpath:honF0.IsPath:=Walk.IsPath.mk' <| by
                   rw [honFsup]
                   exact path_of_idx [3,2,1,0,4]
                  have honFlen:honF0.length=4:=by simp [honF0,honF1,honF2,honF3,Walk.length_cons,Walk.length_nil]
                  obtain ⟨wx,hwx,hlonger⟩ :=
                   escape_indexed p hp [3,2,1,0] 4 (by decide) (by omega) honF0 honFpath honFsup honFlen hx.symm hnin
                  exact (hmax x v _ hwx).not_gt hlonger
                have buildF {j:ℕ} (hjK:4<=j) (hjN:j<=p.length) :
                  ∃ w:G.Walk (p.getVert 3) (p.getVert j),w.IsPath/\w.length=j:=by
                 let buildF3:G.Walk u (p.getVert 4):=Walk.cons h4 Walk.nil
                 let buildF2:G.Walk (p.getVert 1) (p.getVert 4):=Walk.cons hadj1.symm buildF3
                 let buildF1:G.Walk (p.getVert 2) (p.getVert 4):=Walk.cons e12.symm buildF2
                 let buildF0:G.Walk (p.getVert 3) (p.getVert 4):=Walk.cons e23.symm buildF1
                 have buildFsup:buildF0.support=List.map p.getVert [3,2,1,0,4]:=by simp [buildF0,buildF1,buildF2,buildF3,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                 have buildFpath:buildF0.IsPath:=Walk.IsPath.mk' <| by
                  rw [buildFsup]
                  exact path_of_idx [3,2,1,0,4]
                 have buildFlen:buildF0.length=4:=by simp [buildF0,buildF1,buildF2,buildF3,Walk.length_cons,Walk.length_nil]
                 obtain ⟨w0,hw0,hlen0,_⟩ :=
                  extend_indexed p hp [3,2,1,0] 4 j (by decide) hjK hjN buildF0 buildFpath buildFsup
                 refine ⟨w0,hw0,?_⟩
                 calc
                  w0.length=buildF0.length+(j-4):=hlen0
                  _=4+(j-4):=by rw [buildFlen]
                  _=j:=by omega
                have farF {j:ℕ} (hge:10<=j) (hjN:j<=p.length)
                  (hedge:G.Adj (p.getVert 3) (p.getVert j)):False:=by
                 obtain ⟨w,hw,hlen⟩:=buildF (by omega) hjN
                 exact false_of_path_back_ge_ten w hw hedge.symm (by omega) hshort
                by_cases h31:G.Adj (p.getVert 3) (p.getVert 1)
                · exact cyc4 h4 e34.symm h31 hadj1.symm
                   (vert_ne_u (i:=3) (by omega) (by decide)).symm
                   (vert_ne (i:=4) (j:=1) (by omega) (by omega) (by decide))
                · by_cases h35:G.Adj (p.getVert 3) (p.getVert 5)
                  · let w6:G.Walk (p.getVert 7) (p.getVert 8):=Walk.cons e78 Walk.nil
                    let w5:G.Walk (p.getVert 6) (p.getVert 8):=Walk.cons e67 w6
                    let w4:G.Walk (p.getVert 5) (p.getVert 8):=Walk.cons e56 w5
                    let w3:G.Walk (p.getVert 3) (p.getVert 8):=Walk.cons h35 w4
                    let w2:G.Walk (p.getVert 2) (p.getVert 8):=Walk.cons e23 w3
                    let w1:G.Walk (p.getVert 1) (p.getVert 8):=Walk.cons e12 w2
                    let w0:G.Walk u (p.getVert 8):=Walk.cons hadj1 w1
                    have hsup:w0.support=List.map p.getVert [0,1,2,3,5,6,7,8]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                    have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                     rw [hsup]
                     exact path_of_idx [0,1,2,3,5,6,7,8]
                    have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                    exact cycle_from_span w0 hw0 h8.symm (Or.inr hlen)
                  · by_cases h36:G.Adj (p.getVert 3) (p.getVert 6)
                    · exact cyc4 h36 e56.symm e45.symm e34.symm
                       (vert_ne (i:=3) (j:=5) (by omega) (by omega) (by decide))
                       (vert_ne (i:=6) (j:=4) (by omega) (by omega) (by decide))
                    · by_cases h37:G.Adj (p.getVert 3) (p.getVert 7)
                      · let w6:G.Walk (p.getVert 2) (p.getVert 1):=Walk.cons e12.symm Walk.nil
                        let w5:G.Walk (p.getVert 3) (p.getVert 1):=Walk.cons e23.symm w6
                        let w4:G.Walk (p.getVert 7) (p.getVert 1):=Walk.cons h37.symm w5
                        let w3:G.Walk (p.getVert 6) (p.getVert 1):=Walk.cons e67 w4
                        let w2:G.Walk (p.getVert 5) (p.getVert 1):=Walk.cons e56 w3
                        let w1:G.Walk (p.getVert 4) (p.getVert 1):=Walk.cons e45 w2
                        let w0:G.Walk u (p.getVert 1):=Walk.cons h4 w1
                        have hsup:w0.support=List.map p.getVert [0,4,5,6,7,3,2,1]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                        have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                         rw [hsup]
                         exact path_of_idx [0,4,5,6,7,3,2,1]
                        have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                        exact cycle_from_span w0 hw0 hadj1.symm (Or.inr hlen)
                      · by_cases h38:G.Adj (p.getVert 3) (p.getVert 8)
                        · exact cyc4 h4 e34.symm h38 h8.symm
                           (vert_ne_u (i:=3) (by omega) (by decide)).symm
                           (vert_ne (i:=4) (j:=8) (by omega) (by omega) (by decide))
                        ·
                         by_cases qk:9<=p.length/\G.Adj (p.getVert 3) (p.getVert 9)
                         ·
                          obtain ⟨hP9,hedge⟩:=qk
                          by_cases q2_4:G.Adj (p.getVert 2) (p.getVert 4)
                          · exact p4 p hp 0 1 2 4 (e 0) (e 1) (q2_4) (by simpa [Walk.getVert_zero] using (h4).symm)
                          ·
                           by_cases q2_5:G.Adj (p.getVert 2) (p.getVert 5)
                           · exact p4 p hp 2 3 4 5 (e 2) (e 3) (e 4) (q2_5.symm)
                           ·
                            by_cases q2_6:G.Adj (p.getVert 2) (p.getVert 6)
                            · exact p8 p hp 0 4 5 6 2 3 9 8 (by simpa [Walk.getVert_zero] using h4) (e 4) (e 5) (q2_6.symm) (e 2) (hedge) ((e 8).symm) (by simpa [Walk.getVert_zero] using (h8).symm)
                            ·
                             by_cases q2_7:G.Adj (p.getVert 2) (p.getVert 7)
                             · exact p8 p hp 0 1 2 7 8 9 3 4 (e 0) (e 1) (q2_7) (e 7) (e 8) (hedge.symm) (e 3) (by simpa [Walk.getVert_zero] using (h4).symm)
                             ·
                              by_cases q2_8:G.Adj (p.getVert 2) (p.getVert 8)
                              · exact p4 p hp 0 1 2 8 (e 0) (e 1) (q2_8) (by simpa [Walk.getVert_zero] using (h8).symm)
                              ·
                               by_cases q2_9:G.Adj (p.getVert 2) (p.getVert 9)
                               · exact p8 p hp 2 3 4 5 6 7 8 9 (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (q2_9.symm)
                               ·
                                have hneg:=neg_assemble p 2 1 3 (Or.inl (fun h=>h2 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q2_4) (Or.inl q2_5) (Or.inl q2_6) (Or.inl q2_7) (Or.inl q2_8) (Or.inl q2_9)
                                exact (degH p hp hmax hmin hshort hP9 1 3 2 1 0 8 7 6 5 4 3 9 ((e 1).symm) ((e 0).symm) (by simpa [Walk.getVert_zero] using h8) ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) (hedge) hneg).elim
                         ·
                          have hno9:9<=p.length->¬ G.Adj (p.getVert 3) (p.getVert 9):=by
                           intro hlen qh
                           exact qk ⟨hlen,qh⟩
                          have hsub:nbh G (p.getVert 3)⊆({p.getVert 2,p.getVert 4}:Finset V):=by
                            intro x hx
                            have hxadj:G.Adj (p.getVert 3) x:=(mNb G _ x).mp hx
                            obtain ⟨j,hj,hjle⟩ :=
                             (Walk.mem_support_iff_exists_getVert).mp (honF x hxadj)
                            have hjne:j≠3:=by
                             intro hjeq
                             apply hxadj.ne
                             simpa [hjeq] using hj
                            have hjTop:j<=9:=by
                             by_contra hge
                             exact farF (by omega) hjle (hj.symm▸hxadj)
                            by_cases qje:j=9
                            · exact (hno9 (by omega) (by simpa [qje] using ((hj.symm▸hxadj):G.Adj _ (p.getVert j)))).elim
                            ·
                             have hj8:j<=8:=by omega
                             have hjc:j=0\/j=1\/j=2\/j=4\/j=5\/j=6\/j=7\/j=8:=by omega
                             rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                             · have hadj0:G.Adj (p.getVert 3) (p.getVert 0):=hj.symm▸hxadj
                               have hadjU:G.Adj (p.getVert 3) u:=by simpa [Walk.getVert_zero] using hadj0
                               exact (hno3 hadjU.symm).elim
                             · exact (h31 (hj.symm▸hxadj)).elim
                             · exact Finset.mem_insert.mpr (Or.inl hj.symm)
                             · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
                             · exact (h35 (hj.symm▸hxadj)).elim
                             · exact (h36 (hj.symm▸hxadj)).elim
                             · exact (h37 (hj.symm▸hxadj)).elim
                             · exact (h38 (hj.symm▸hxadj)).elim
                          exact (fewN (hmin.trans (G.minDegree_le_degree _)) hsub).elim
              · have hsub:nbh G u⊆({p.getVert 1,p.getVert 4}:Finset V):=by
                  intro t ht
                  have htadj:G.Adj u t:=(mNb G u t).mp ht
                  obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
                  have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
                  have hne2:n≠2:=by
                   intro h
                   exact h2 (h▸htadj')
                  have hne3:n≠3:=by
                   intro h
                   exact hno3 (h▸htadj')
                  have hne5:n≠5:=by
                   intro h
                   exact h5 (h▸htadj')
                  have hne6:n≠6:=by
                   intro h
                   exact hno6 (h▸htadj')
                  have hne7:n≠7:=by
                   intro h
                   exact hno7 (h▸htadj')
                  have hne8:n≠8:=by
                   intro h
                   exact h8 (h▸htadj')
                  have hnor:n=1\/n=4:=by omega
                  rcases hnor with rfl|rfl
                  · exact Finset.mem_insert.mpr (Or.inl hn.symm)
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
                exact (fewN hdeg_u hsub).elim
          · by_cases h5:G.Adj u (p.getVert 5)
            · by_cases h6:G.Adj u (p.getVert 6)
              · have hno8:¬ G.Adj u (p.getVert 8):=by
                  intro h
                  exact hdiff2 ⟨6,by omega,h6,by simpa [show (6+2)=8 by decide] using h⟩
                have honE:∀ x,G.Adj (p.getVert 1) x->x∈p.support:=by
                 intro x hx
                 by_contra hnin
                 let honE5:G.Walk u (p.getVert 6):=Walk.cons h6 Walk.nil
                 let honE4:G.Walk (p.getVert 5) (p.getVert 6):=Walk.cons h5.symm honE5
                 let honE3:G.Walk (p.getVert 4) (p.getVert 6):=Walk.cons e45 honE4
                 let honE2:G.Walk (p.getVert 3) (p.getVert 6):=Walk.cons e34 honE3
                 let honE1:G.Walk (p.getVert 2) (p.getVert 6):=Walk.cons e23 honE2
                 let honE0:G.Walk (p.getVert 1) (p.getVert 6):=Walk.cons e12 honE1
                 have honEsup:honE0.support=List.map p.getVert [1,2,3,4,5,0,6]:=by simp [honE0,honE1,honE2,honE3,honE4,honE5,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                 have honEpath:honE0.IsPath:=Walk.IsPath.mk' <| by
                  rw [honEsup]
                  exact path_of_idx [1,2,3,4,5,0,6]
                 have honElen:honE0.length=6:=by simp [honE0,honE1,honE2,honE3,honE4,honE5,Walk.length_cons,Walk.length_nil]
                 obtain ⟨wx,hwx,hlonger⟩ :=
                  escape_indexed p hp [1,2,3,4,5,0] 6 (by decide) (by omega) honE0 honEpath honEsup honElen hx.symm hnin
                 exact (hmax x v _ hwx).not_gt hlonger
                have buildE {j:ℕ} (hjK:6<=j) (hjN:j<=p.length) :
                  ∃ w:G.Walk (p.getVert 1) (p.getVert j),w.IsPath/\w.length=j:=by
                 let buildE5:G.Walk u (p.getVert 6):=Walk.cons h6 Walk.nil
                 let buildE4:G.Walk (p.getVert 5) (p.getVert 6):=Walk.cons h5.symm buildE5
                 let buildE3:G.Walk (p.getVert 4) (p.getVert 6):=Walk.cons e45 buildE4
                 let buildE2:G.Walk (p.getVert 3) (p.getVert 6):=Walk.cons e34 buildE3
                 let buildE1:G.Walk (p.getVert 2) (p.getVert 6):=Walk.cons e23 buildE2
                 let buildE0:G.Walk (p.getVert 1) (p.getVert 6):=Walk.cons e12 buildE1
                 have buildEsup:buildE0.support=List.map p.getVert [1,2,3,4,5,0,6]:=by simp [buildE0,buildE1,buildE2,buildE3,buildE4,buildE5,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                 have buildEpath:buildE0.IsPath:=Walk.IsPath.mk' <| by
                  rw [buildEsup]
                  exact path_of_idx [1,2,3,4,5,0,6]
                 have buildElen:buildE0.length=6:=by simp [buildE0,buildE1,buildE2,buildE3,buildE4,buildE5,Walk.length_cons,Walk.length_nil]
                 obtain ⟨w0,hw0,hlen0,_⟩ :=
                  extend_indexed p hp [1,2,3,4,5,0] 6 j (by decide) hjK hjN buildE0 buildEpath buildEsup
                 refine ⟨w0,hw0,?_⟩
                 calc
                  w0.length=buildE0.length+(j-6):=hlen0
                  _=6+(j-6):=by rw [buildElen]
                  _=j:=by omega
                have farE {j:ℕ} (hge:10<=j) (hjN:j<=p.length)
                  (hedge:G.Adj (p.getVert 1) (p.getVert j)):False:=by
                 obtain ⟨w,hw,hlen⟩:=buildE (by omega) hjN
                 exact false_of_path_back_ge_ten w hw hedge.symm (by omega) hshort
                by_cases h14:G.Adj (p.getVert 1) (p.getVert 4)
                · exact cyc4 h5 e45.symm h14.symm hadj1.symm
                   (vert_ne_u (i:=4) (by omega) (by decide)).symm
                   (vert_ne (i:=5) (j:=1) (by omega) (by omega) (by decide))
                · by_cases h15:G.Adj (p.getVert 1) (p.getVert 5)
                  · exact cyc4 h6 e56.symm h15.symm hadj1.symm
                     (vert_ne_u (i:=5) (by omega) (by decide)).symm
                     (vert_ne (i:=6) (j:=1) (by omega) (by omega) (by decide))
                  · by_cases h16:G.Adj (p.getVert 1) (p.getVert 6)
                    · exact cyc4 hadj1.symm h5 e56 h16.symm
                       (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                       (vert_ne_u (i:=6) (by omega) (by decide)).symm
                    · by_cases h17:G.Adj (p.getVert 1) (p.getVert 7)
                      · exact cyc4 h6 e67 h17.symm hadj1.symm
                         (vert_ne_u (i:=7) (by omega) (by decide)).symm
                         (vert_ne (i:=6) (j:=1) (by omega) (by omega) (by decide))
                      · by_cases h18:G.Adj (p.getVert 1) (p.getVert 8)
                        · exact eight18 h18.symm
                        · by_cases h13:G.Adj (p.getVert 1) (p.getVert 3)
                          · have hon2:∀ x,G.Adj (p.getVert 2) x->x∈p.support:=by
                              intro x hx
                              by_contra hnin
                              let hon25:G.Walk u (p.getVert 6):=Walk.cons h6 Walk.nil
                              let hon24:G.Walk (p.getVert 5) (p.getVert 6):=Walk.cons h5.symm hon25
                              let hon23:G.Walk (p.getVert 4) (p.getVert 6):=Walk.cons e45 hon24
                              let hon22:G.Walk (p.getVert 3) (p.getVert 6):=Walk.cons e34 hon23
                              let hon21:G.Walk (p.getVert 1) (p.getVert 6):=Walk.cons h13 hon22
                              let hon20:G.Walk (p.getVert 2) (p.getVert 6):=Walk.cons e12.symm hon21
                              have hon2sup:hon20.support=List.map p.getVert [2,1,3,4,5,0,6]:=by simp [hon20,hon21,hon22,hon23,hon24,hon25,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                              have hon2path:hon20.IsPath:=Walk.IsPath.mk' <| by
                               rw [hon2sup]
                               exact path_of_idx [2,1,3,4,5,0,6]
                              have hon2len:hon20.length=6:=by simp [hon20,hon21,hon22,hon23,hon24,hon25,Walk.length_cons,Walk.length_nil]
                              obtain ⟨wx,hwx,hlonger⟩ :=
                               escape_indexed p hp [2,1,3,4,5,0] 6 (by decide) (by omega) hon20 hon2path hon2sup hon2len hx.symm hnin
                              exact (hmax x v _ hwx).not_gt hlonger
                            have build2 {j:ℕ} (hjK:6<=j) (hjN:j<=p.length) :
                              ∃ w:G.Walk (p.getVert 2) (p.getVert j),w.IsPath/\w.length=j:=by
                             let build25:G.Walk u (p.getVert 6):=Walk.cons h6 Walk.nil
                             let build24:G.Walk (p.getVert 5) (p.getVert 6):=Walk.cons h5.symm build25
                             let build23:G.Walk (p.getVert 4) (p.getVert 6):=Walk.cons e45 build24
                             let build22:G.Walk (p.getVert 3) (p.getVert 6):=Walk.cons e34 build23
                             let build21:G.Walk (p.getVert 1) (p.getVert 6):=Walk.cons h13 build22
                             let build20:G.Walk (p.getVert 2) (p.getVert 6):=Walk.cons e12.symm build21
                             have build2sup:build20.support=List.map p.getVert [2,1,3,4,5,0,6]:=by simp [build20,build21,build22,build23,build24,build25,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                             have build2path:build20.IsPath:=Walk.IsPath.mk' <| by
                              rw [build2sup]
                              exact path_of_idx [2,1,3,4,5,0,6]
                             have build2len:build20.length=6:=by simp [build20,build21,build22,build23,build24,build25,Walk.length_cons,Walk.length_nil]
                             obtain ⟨w0,hw0,hlen0,_⟩ :=
                              extend_indexed p hp [2,1,3,4,5,0] 6 j (by decide) hjK hjN build20 build2path build2sup
                             refine ⟨w0,hw0,?_⟩
                             calc
                              w0.length=build20.length+(j-6):=hlen0
                              _=6+(j-6):=by rw [build2len]
                              _=j:=by omega
                            have far2 {j:ℕ} (hge:10<=j) (hjN:j<=p.length)
                              (hedge:G.Adj (p.getVert 2) (p.getVert j)):False:=by
                             obtain ⟨w,hw,hlen⟩:=build2 (by omega) hjN
                             exact false_of_path_back_ge_ten w hw hedge.symm (by omega) hshort
                            by_cases h20:G.Adj (p.getVert 2) u
                            · exact cyc4 hadj1 h13 e23.symm h20
                               (vert_ne_u (i:=3) (by omega) (by decide)).symm
                               (vert_ne (i:=1) (j:=2) (by omega) (by omega) (by decide))
                            · by_cases h24:G.Adj (p.getVert 2) (p.getVert 4)
                              · exact cyc4 e12 h24 e34.symm h13.symm
                                 (vert_ne (i:=1) (j:=4) (by omega) (by omega) (by decide))
                                 (vert_ne (i:=2) (j:=3) (by omega) (by omega) (by decide))
                              · by_cases h25:G.Adj (p.getVert 2) (p.getVert 5)
                                · exact cyc4 hadj1 e12 h25 h5.symm
                                   (vert_ne_u (i:=2) (by omega) (by decide)).symm
                                   (vert_ne (i:=1) (j:=5) (by omega) (by omega) (by decide))
                                · by_cases h26:G.Adj (p.getVert 2) (p.getVert 6)
                                  · exact cyc4 hadj1 e12 h26 h6.symm
                                     (vert_ne_u (i:=2) (by omega) (by decide)).symm
                                     (vert_ne (i:=1) (j:=6) (by omega) (by omega) (by decide))
                                  · by_cases h27:G.Adj (p.getVert 2) (p.getVert 7)
                                    · let w6:G.Walk (p.getVert 6) (p.getVert 7):=Walk.cons e67 Walk.nil
                                      let w5:G.Walk u (p.getVert 7):=Walk.cons h6 w6
                                      let w4:G.Walk (p.getVert 5) (p.getVert 7):=Walk.cons h5.symm w5
                                      let w3:G.Walk (p.getVert 4) (p.getVert 7):=Walk.cons e45 w4
                                      let w2:G.Walk (p.getVert 3) (p.getVert 7):=Walk.cons e34 w3
                                      let w1:G.Walk (p.getVert 1) (p.getVert 7):=Walk.cons h13 w2
                                      let w0:G.Walk (p.getVert 2) (p.getVert 7):=Walk.cons e12.symm w1
                                      have hsup:w0.support=List.map p.getVert [2,1,3,4,5,0,6,7]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                                      have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                                       rw [hsup]
                                       exact path_of_idx [2,1,3,4,5,0,6,7]
                                      have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                                      exact cycle_from_span w0 hw0 h27.symm (Or.inr hlen)
                                    · by_cases h28:G.Adj (p.getVert 2) (p.getVert 8)
                                      · let w6:G.Walk (p.getVert 7) (p.getVert 8):=Walk.cons e78 Walk.nil
                                        let w5:G.Walk (p.getVert 6) (p.getVert 8):=Walk.cons e67 w6
                                        let w4:G.Walk u (p.getVert 8):=Walk.cons h6 w5
                                        let w3:G.Walk (p.getVert 5) (p.getVert 8):=Walk.cons h5.symm w4
                                        let w2:G.Walk (p.getVert 4) (p.getVert 8):=Walk.cons e45 w3
                                        let w1:G.Walk (p.getVert 3) (p.getVert 8):=Walk.cons e34 w2
                                        let w0:G.Walk (p.getVert 2) (p.getVert 8):=Walk.cons e23 w1
                                        have hsup:w0.support=List.map p.getVert [2,3,4,5,0,6,7,8]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                                        have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                                         rw [hsup]
                                         exact path_of_idx [2,3,4,5,0,6,7,8]
                                        have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                                        exact cycle_from_span w0 hw0 h28.symm (Or.inr hlen)
                                      ·
                                       by_cases qk:9<=p.length/\G.Adj (p.getVert 2) (p.getVert 9)
                                       ·
                                        obtain ⟨hP9,hedge⟩:=qk
                                        exact p8 p hp 2 3 4 5 6 7 8 9 (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (hedge.symm)
                                       ·
                                        have hno9:9<=p.length->¬ G.Adj (p.getVert 2) (p.getVert 9):=by
                                         intro hlen qh
                                         exact qk ⟨hlen,qh⟩
                                        have hsub:nbh G (p.getVert 2)⊆({p.getVert 1,p.getVert 3}:Finset V):=by
                                          intro x hx
                                          have hxadj:G.Adj (p.getVert 2) x:=(mNb G _ x).mp hx
                                          obtain ⟨j,hj,hjle⟩ :=
                                           (Walk.mem_support_iff_exists_getVert).mp (hon2 x hxadj)
                                          have hjne:j≠2:=by
                                           intro hjeq
                                           apply hxadj.ne
                                           simpa [hjeq] using hj
                                          have hjTop:j<=9:=by
                                           by_contra hge
                                           exact far2 (by omega) hjle (hj.symm▸hxadj)
                                          by_cases qje:j=9
                                          · exact (hno9 (by omega) (by simpa [qje] using ((hj.symm▸hxadj):G.Adj _ (p.getVert j)))).elim
                                          ·
                                           have hj8:j<=8:=by omega
                                           have hjc:j=0\/j=1\/j=3\/j=4\/j=5\/j=6\/j=7\/j=8:=by omega
                                           rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                                           · have hadj0:G.Adj (p.getVert 2) (p.getVert 0):=hj.symm▸hxadj
                                             have hadjU:G.Adj (p.getVert 2) u:=by simpa [Walk.getVert_zero] using hadj0
                                             exact (h20 hadjU).elim
                                           · exact Finset.mem_insert.mpr (Or.inl hj.symm)
                                           · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
                                           · exact (h24 (hj.symm▸hxadj)).elim
                                           · exact (h25 (hj.symm▸hxadj)).elim
                                           · exact (h26 (hj.symm▸hxadj)).elim
                                           · exact (h27 (hj.symm▸hxadj)).elim
                                           · exact (h28 (hj.symm▸hxadj)).elim
                                        exact (fewN (hmin.trans (G.minDegree_le_degree _)) hsub).elim
                          ·
                           by_cases qk:9<=p.length/\G.Adj (p.getVert 1) (p.getVert 9)
                           ·
                            obtain ⟨hP9,hedge⟩:=qk
                            by_cases q8_0:G.Adj (p.getVert 8) (p.getVert 0)
                            · exact p4 p hp 0 1 9 8 (e 0) (hedge) ((e 8).symm) ((q8_0.symm).symm)
                            ·
                             by_cases q8_1:G.Adj (p.getVert 8) (p.getVert 1)
                             · exact p8 p hp 1 2 3 4 5 6 7 8 (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) ((q8_1.symm).symm)
                             ·
                              by_cases q8_2:G.Adj (p.getVert 8) (p.getVert 2)
                              · exact p4 p hp 1 2 8 9 (e 1) (q8_2.symm) (e 8) (hedge.symm)
                              ·
                               by_cases q8_3:G.Adj (p.getVert 8) (p.getVert 3)
                               · exact p8 p hp 0 1 2 3 8 7 6 5 (e 0) (e 1) (e 2) (q8_3.symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) (by simpa [Walk.getVert_zero] using (h5).symm)
                               ·
                                by_cases q8_4:G.Adj (p.getVert 8) (p.getVert 4)
                                · exact p8 p hp 0 1 2 3 4 8 7 6 (e 0) (e 1) (e 2) (e 3) (q8_4.symm) ((e 7).symm) ((e 6).symm) (by simpa [Walk.getVert_zero] using (h6).symm)
                                ·
                                 by_cases q8_5:G.Adj (p.getVert 8) (p.getVert 5)
                                 · exact p4 p hp 5 6 7 8 (e 5) (e 6) (e 7) ((q8_5.symm).symm)
                                 ·
                                  by_cases q8_6:G.Adj (p.getVert 8) (p.getVert 6)
                                  · exact p8 p hp 1 2 3 4 5 6 8 9 (e 1) (e 2) (e 3) (e 4) (e 5) (q8_6.symm) (e 8) (hedge.symm)
                                  ·
                                   have hneg:=neg_assemble p 8 7 9 (Or.inl q8_0) (Or.inl q8_1) (Or.inl q8_2) (Or.inl q8_3) (Or.inl q8_4) (Or.inl q8_5) (Or.inl q8_6) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
                                   exact (degH p hp hmax hmin hshort hP9 7 9 8 7 6 0 5 4 3 2 1 9 ((e 7).symm) ((e 6).symm) (by simpa [Walk.getVert_zero] using (h6).symm) (by simpa [Walk.getVert_zero] using h5) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) (hedge) hneg).elim
                           ·
                            have hno9:9<=p.length->¬ G.Adj (p.getVert 1) (p.getVert 9):=by
                             intro hlen qh
                             exact qk ⟨hlen,qh⟩
                            have hsub:nbh G (p.getVert 1)⊆({u,p.getVert 2}:Finset V):=by
                              intro x hx
                              have hxadj:G.Adj (p.getVert 1) x:=(mNb G _ x).mp hx
                              obtain ⟨j,hj,hjle⟩ :=
                               (Walk.mem_support_iff_exists_getVert).mp (honE x hxadj)
                              have hjne:j≠1:=by
                               intro hjeq
                               apply hxadj.ne
                               simpa [hjeq] using hj
                              have hjTop:j<=9:=by
                               by_contra hge
                               exact farE (by omega) hjle (hj.symm▸hxadj)
                              by_cases qje:j=9
                              · exact (hno9 (by omega) (by simpa [qje] using ((hj.symm▸hxadj):G.Adj _ (p.getVert j)))).elim
                              ·
                               have hj8:j<=8:=by omega
                               have hjc:j=0\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7\/j=8:=by omega
                               rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                               · exact Finset.mem_insert.mpr (Or.inl (by simpa [Walk.getVert_zero] using hj.symm))
                               · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
                               · exact (h13 (hj.symm▸hxadj)).elim
                               · exact (h14 (hj.symm▸hxadj)).elim
                               · exact (h15 (hj.symm▸hxadj)).elim
                               · exact (h16 (hj.symm▸hxadj)).elim
                               · exact (h17 (hj.symm▸hxadj)).elim
                               · exact (h18 (hj.symm▸hxadj)).elim
                            exact (fewN (hmin.trans (G.minDegree_le_degree _)) hsub).elim
              · by_cases h8:G.Adj u (p.getVert 8)
                · have honG:∀ x,G.Adj (p.getVert 4) x->x∈p.support:=by
                    intro x hx
                    by_contra hnin
                    let honG4:G.Walk u (p.getVert 5):=Walk.cons h5 Walk.nil
                    let honG3:G.Walk (p.getVert 1) (p.getVert 5):=Walk.cons hadj1.symm honG4
                    let honG2:G.Walk (p.getVert 2) (p.getVert 5):=Walk.cons e12.symm honG3
                    let honG1:G.Walk (p.getVert 3) (p.getVert 5):=Walk.cons e23.symm honG2
                    let honG0:G.Walk (p.getVert 4) (p.getVert 5):=Walk.cons e34.symm honG1
                    have honGsup:honG0.support=List.map p.getVert [4,3,2,1,0,5]:=by simp [honG0,honG1,honG2,honG3,honG4,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                    have honGpath:honG0.IsPath:=Walk.IsPath.mk' <| by
                     rw [honGsup]
                     exact path_of_idx [4,3,2,1,0,5]
                    have honGlen:honG0.length=5:=by simp [honG0,honG1,honG2,honG3,honG4,Walk.length_cons,Walk.length_nil]
                    obtain ⟨wx,hwx,hlonger⟩ :=
                     escape_indexed p hp [4,3,2,1,0] 5 (by decide) (by omega) honG0 honGpath honGsup honGlen hx.symm hnin
                    exact (hmax x v _ hwx).not_gt hlonger
                  have buildG {j:ℕ} (hjK:5<=j) (hjN:j<=p.length) :
                    ∃ w:G.Walk (p.getVert 4) (p.getVert j),w.IsPath/\w.length=j:=by
                   let buildG4:G.Walk u (p.getVert 5):=Walk.cons h5 Walk.nil
                   let buildG3:G.Walk (p.getVert 1) (p.getVert 5):=Walk.cons hadj1.symm buildG4
                   let buildG2:G.Walk (p.getVert 2) (p.getVert 5):=Walk.cons e12.symm buildG3
                   let buildG1:G.Walk (p.getVert 3) (p.getVert 5):=Walk.cons e23.symm buildG2
                   let buildG0:G.Walk (p.getVert 4) (p.getVert 5):=Walk.cons e34.symm buildG1
                   have buildGsup:buildG0.support=List.map p.getVert [4,3,2,1,0,5]:=by simp [buildG0,buildG1,buildG2,buildG3,buildG4,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                   have buildGpath:buildG0.IsPath:=Walk.IsPath.mk' <| by
                    rw [buildGsup]
                    exact path_of_idx [4,3,2,1,0,5]
                   have buildGlen:buildG0.length=5:=by simp [buildG0,buildG1,buildG2,buildG3,buildG4,Walk.length_cons,Walk.length_nil]
                   obtain ⟨w0,hw0,hlen0,_⟩ :=
                    extend_indexed p hp [4,3,2,1,0] 5 j (by decide) hjK hjN buildG0 buildGpath buildGsup
                   refine ⟨w0,hw0,?_⟩
                   calc
                    w0.length=buildG0.length+(j-5):=hlen0
                    _=5+(j-5):=by rw [buildGlen]
                    _=j:=by omega
                  have farG {j:ℕ} (hge:10<=j) (hjN:j<=p.length)
                    (hedge:G.Adj (p.getVert 4) (p.getVert j)):False:=by
                   obtain ⟨w,hw,hlen⟩:=buildG (by omega) hjN
                   exact false_of_path_back_ge_ten w hw hedge.symm (by omega) hshort
                  by_cases h41:G.Adj (p.getVert 4) (p.getVert 1)
                  · exact cyc4 h5 e45.symm h41 hadj1.symm
                     (vert_ne_u (i:=4) (by omega) (by decide)).symm
                     (vert_ne (i:=5) (j:=1) (by omega) (by omega) (by decide))
                  · by_cases h42:G.Adj (p.getVert 4) (p.getVert 2)
                    · let w6:G.Walk (p.getVert 7) (p.getVert 8):=Walk.cons e78 Walk.nil
                      let w5:G.Walk (p.getVert 6) (p.getVert 8):=Walk.cons e67 w6
                      let w4:G.Walk (p.getVert 5) (p.getVert 8):=Walk.cons e56 w5
                      let w3:G.Walk (p.getVert 4) (p.getVert 8):=Walk.cons e45 w4
                      let w2:G.Walk (p.getVert 2) (p.getVert 8):=Walk.cons h42.symm w3
                      let w1:G.Walk (p.getVert 1) (p.getVert 8):=Walk.cons e12 w2
                      let w0:G.Walk u (p.getVert 8):=Walk.cons hadj1 w1
                      have hsup:w0.support=List.map p.getVert [0,1,2,4,5,6,7,8]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                      have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                       rw [hsup]
                       exact path_of_idx [0,1,2,4,5,6,7,8]
                      have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                      exact cycle_from_span w0 hw0 h8.symm (Or.inr hlen)
                    · by_cases h46:G.Adj (p.getVert 4) (p.getVert 6)
                      · let w6:G.Walk (p.getVert 7) (p.getVert 8):=Walk.cons e78 Walk.nil
                        let w5:G.Walk (p.getVert 6) (p.getVert 8):=Walk.cons e67 w6
                        let w4:G.Walk (p.getVert 4) (p.getVert 8):=Walk.cons h46 w5
                        let w3:G.Walk (p.getVert 3) (p.getVert 8):=Walk.cons e34 w4
                        let w2:G.Walk (p.getVert 2) (p.getVert 8):=Walk.cons e23 w3
                        let w1:G.Walk (p.getVert 1) (p.getVert 8):=Walk.cons e12 w2
                        let w0:G.Walk u (p.getVert 8):=Walk.cons hadj1 w1
                        have hsup:w0.support=List.map p.getVert [0,1,2,3,4,6,7,8]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                        have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                         rw [hsup]
                         exact path_of_idx [0,1,2,3,4,6,7,8]
                        have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                        exact cycle_from_span w0 hw0 h8.symm (Or.inr hlen)
                      · by_cases h47:G.Adj (p.getVert 4) (p.getVert 7)
                        · let w6:G.Walk (p.getVert 2) (p.getVert 1):=Walk.cons e12.symm Walk.nil
                          let w5:G.Walk (p.getVert 3) (p.getVert 1):=Walk.cons e23.symm w6
                          let w4:G.Walk (p.getVert 4) (p.getVert 1):=Walk.cons e34.symm w5
                          let w3:G.Walk (p.getVert 7) (p.getVert 1):=Walk.cons h47.symm w4
                          let w2:G.Walk (p.getVert 6) (p.getVert 1):=Walk.cons e67 w3
                          let w1:G.Walk (p.getVert 5) (p.getVert 1):=Walk.cons e56 w2
                          let w0:G.Walk u (p.getVert 1):=Walk.cons h5 w1
                          have hsup:w0.support=List.map p.getVert [0,5,6,7,4,3,2,1]:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.support_cons,Walk.support_nil,Walk.getVert_zero]
                          have hw0:w0.IsPath:=Walk.IsPath.mk' <| by
                           rw [hsup]
                           exact path_of_idx [0,5,6,7,4,3,2,1]
                          have hlen:w0.length=7:=by simp [w0,w1,w2,w3,w4,w5,w6,Walk.length_cons,Walk.length_nil]
                          exact cycle_from_span w0 hw0 hadj1.symm (Or.inr hlen)
                        · by_cases h48:G.Adj (p.getVert 4) (p.getVert 8)
                          · exact cyc4 h5 e45.symm h48 h8.symm
                             (vert_ne_u (i:=4) (by omega) (by decide)).symm
                             (vert_ne (i:=5) (j:=8) (by omega) (by omega) (by decide))
                          ·
                           by_cases qk:9<=p.length/\G.Adj (p.getVert 4) (p.getVert 9)
                           ·
                            obtain ⟨hP9,hedge⟩:=qk
                            by_cases q7_1:G.Adj (p.getVert 7) (p.getVert 1)
                            · exact p4 p hp 0 1 7 8 (e 0) (q7_1.symm) (e 7) (by simpa [Walk.getVert_zero] using (h8).symm)
                            ·
                             by_cases q7_2:G.Adj (p.getVert 7) (p.getVert 2)
                             · exact p8 p hp 0 1 2 7 8 9 4 5 (e 0) (e 1) (q7_2.symm) (e 7) (e 8) (hedge.symm) (e 4) (by simpa [Walk.getVert_zero] using (h5).symm)
                             ·
                              by_cases q7_3:G.Adj (p.getVert 7) (p.getVert 3)
                              · exact p8 p hp 0 5 6 7 3 4 9 8 (by simpa [Walk.getVert_zero] using h5) (e 5) (e 6) ((q7_3.symm).symm) (e 3) (hedge) ((e 8).symm) (by simpa [Walk.getVert_zero] using (h8).symm)
                              ·
                               by_cases q7_4:G.Adj (p.getVert 7) (p.getVert 4)
                               · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) ((q7_4.symm).symm)
                               ·
                                by_cases q7_5:G.Adj (p.getVert 7) (p.getVert 5)
                                · exact p4 p hp 0 5 7 8 (by simpa [Walk.getVert_zero] using h5) (q7_5.symm) (e 7) (by simpa [Walk.getVert_zero] using (h8).symm)
                                ·
                                 by_cases q7_9:G.Adj (p.getVert 7) (p.getVert 9)
                                 · exact p8 p hp 0 1 2 3 4 9 7 8 (e 0) (e 1) (e 2) (e 3) (hedge) (q7_9.symm) (e 7) (by simpa [Walk.getVert_zero] using (h8).symm)
                                 ·
                                  have hneg:=neg_assemble p 7 6 8 (Or.inl (fun h=>hno7 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q7_1) (Or.inl q7_2) (Or.inl q7_3) (Or.inl q7_4) (Or.inl q7_5) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q7_9)
                                  exact (degH p hp hmax hmin hshort hP9 6 8 7 6 5 4 3 2 1 0 8 9 ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (by simpa [Walk.getVert_zero] using h8) (e 8) hneg).elim
                           ·
                            have hno9:9<=p.length->¬ G.Adj (p.getVert 4) (p.getVert 9):=by
                             intro hlen qh
                             exact qk ⟨hlen,qh⟩
                            have hsub:nbh G (p.getVert 4)⊆({p.getVert 3,p.getVert 5}:Finset V):=by
                              intro x hx
                              have hxadj:G.Adj (p.getVert 4) x:=(mNb G _ x).mp hx
                              obtain ⟨j,hj,hjle⟩ :=
                               (Walk.mem_support_iff_exists_getVert).mp (honG x hxadj)
                              have hjne:j≠4:=by
                               intro hjeq
                               apply hxadj.ne
                               simpa [hjeq] using hj
                              have hjTop:j<=9:=by
                               by_contra hge
                               exact farG (by omega) hjle (hj.symm▸hxadj)
                              by_cases qje:j=9
                              · exact (hno9 (by omega) (by simpa [qje] using ((hj.symm▸hxadj):G.Adj _ (p.getVert j)))).elim
                              ·
                               have hj8:j<=8:=by omega
                               have hjc:j=0\/j=1\/j=2\/j=3\/j=5\/j=6\/j=7\/j=8:=by omega
                               rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                               · have hadj0:G.Adj (p.getVert 4) (p.getVert 0):=hj.symm▸hxadj
                                 have hadjU:G.Adj (p.getVert 4) u:=by simpa [Walk.getVert_zero] using hadj0
                                 exact (h4 hadjU.symm).elim
                               · exact (h41 (hj.symm▸hxadj)).elim
                               · exact (h42 (hj.symm▸hxadj)).elim
                               · exact Finset.mem_insert.mpr (Or.inl hj.symm)
                               · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))
                               · exact (h46 (hj.symm▸hxadj)).elim
                               · exact (h47 (hj.symm▸hxadj)).elim
                               · exact (h48 (hj.symm▸hxadj)).elim
                            exact (fewN (hmin.trans (G.minDegree_le_degree _)) hsub).elim
                · have hsub:nbh G u⊆({p.getVert 1,p.getVert 5}:Finset V):=by
                    intro t ht
                    have htadj:G.Adj u t:=(mNb G u t).mp ht
                    obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
                    have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
                    have hne2:n≠2:=by
                     intro h
                     exact h2 (h▸htadj')
                    have hne3:n≠3:=by
                     intro h
                     exact hno3 (h▸htadj')
                    have hne4:n≠4:=by
                     intro h
                     exact h4 (h▸htadj')
                    have hne6:n≠6:=by
                     intro h
                     exact h6 (h▸htadj')
                    have hne7:n≠7:=by
                     intro h
                     exact hno7 (h▸htadj')
                    have hne8:n≠8:=by
                     intro h
                     exact h8 (h▸htadj')
                    have hnor:n=1\/n=5:=by omega
                    rcases hnor with rfl|rfl
                    · exact Finset.mem_insert.mpr (Or.inl hn.symm)
                    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
                  exact (fewN hdeg_u hsub).elim
            · by_cases h6:G.Adj u (p.getVert 6)
              · have hno8:¬ G.Adj u (p.getVert 8):=by
                  intro h
                  exact hdiff2 ⟨6,by omega,h6,by simpa [show (6+2)=8 by decide] using h⟩
                have hsub:nbh G u⊆({p.getVert 1,p.getVert 6}:Finset V):=by
                 intro t ht
                 have htadj:G.Adj u t:=(mNb G u t).mp ht
                 obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
                 have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
                 have hne2:n≠2:=by
                  intro h
                  exact h2 (h▸htadj')
                 have hne3:n≠3:=by
                  intro h
                  exact hno3 (h▸htadj')
                 have hne4:n≠4:=by
                  intro h
                  exact h4 (h▸htadj')
                 have hne5:n≠5:=by
                  intro h
                  exact h5 (h▸htadj')
                 have hne7:n≠7:=by
                  intro h
                  exact hno7 (h▸htadj')
                 have hne8:n≠8:=by
                  intro h
                  exact hno8 (h▸htadj')
                 have hnor:n=1\/n=6:=by omega
                 rcases hnor with rfl|rfl
                 · exact Finset.mem_insert.mpr (Or.inl hn.symm)
                 · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
                exact (fewN hdeg_u hsub).elim
              · by_cases h8:G.Adj u (p.getVert 8)
                · have hsub:nbh G u⊆({p.getVert 1,p.getVert 8}:Finset V):=by
                    intro t ht
                    have htadj:G.Adj u t:=(mNb G u t).mp ht
                    obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
                    have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
                    have hne2:n≠2:=by
                     intro h
                     exact h2 (h▸htadj')
                    have hne3:n≠3:=by
                     intro h
                     exact hno3 (h▸htadj')
                    have hne4:n≠4:=by
                     intro h
                     exact h4 (h▸htadj')
                    have hne5:n≠5:=by
                     intro h
                     exact h5 (h▸htadj')
                    have hne6:n≠6:=by
                     intro h
                     exact h6 (h▸htadj')
                    have hne7:n≠7:=by
                     intro h
                     exact hno7 (h▸htadj')
                    have hnor:n=1\/n=8:=by omega
                    rcases hnor with rfl|rfl
                    · exact Finset.mem_insert.mpr (Or.inl hn.symm)
                    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
                  exact (fewN hdeg_u hsub).elim
                · have hsub:nbh G u⊆({p.getVert 1,p.getVert 2}:Finset V):=by
                    intro t ht
                    have htadj:G.Adj u t:=(mNb G u t).mp ht
                    obtain ⟨n,hn1le,hnle,hn⟩:=idx htadj
                    have htadj':G.Adj u (p.getVert n):=hn.symm▸htadj
                    have hne2:n≠2:=by
                     intro h
                     exact h2 (h▸htadj')
                    have hne3:n≠3:=by
                     intro h
                     exact hno3 (h▸htadj')
                    have hne4:n≠4:=by
                     intro h
                     exact h4 (h▸htadj')
                    have hne5:n≠5:=by
                     intro h
                     exact h5 (h▸htadj')
                    have hne6:n≠6:=by
                     intro h
                     exact h6 (h▸htadj')
                    have hne7:n≠7:=by
                     intro h
                     exact hno7 (h▸htadj')
                    have hne8:n≠8:=by
                     intro h
                     exact h8 (h▸htadj')
                    have hnOnly:n=1:=by omega
                    subst hnOnly
                    exact Finset.mem_insert.mpr (Or.inl hn.symm)
                  exact (fewN hdeg_u hsub).elim
       ·
        have hb_eq:b=9:=by omega
        have hP9:9<=p.length:=by omega
        have h9:G.Adj u (p.getVert 9):=by simpa [hb_eq] using hback.symm
        have h9v:G.Adj (p.getVert 0) (p.getVert 9):=by simpa [Walk.getVert_zero] using h9
        by_cases h2:G.Adj u (p.getVert 2)
        ·
         have h2v:G.Adj (p.getVert 0) (p.getVert 2):=by simpa [Walk.getVert_zero] using h2
         by_cases h4:G.Adj u (p.getVert 4)
         · exact (hdiff2 ⟨2,by omega,h2,by simpa [show (2+2)=4 by decide] using h4⟩).elim
         ·
          by_cases h8:G.Adj u (p.getVert 8)
          · exact (hdiff6 ⟨2,by omega,h2,by simpa [show (2+6)=8 by decide] using h8⟩).elim
          ·
           by_cases h5:G.Adj u (p.getVert 5)
           ·
            have h5v:G.Adj (p.getVert 0) (p.getVert 5):=by simpa [Walk.getVert_zero] using h5
            by_cases h6:G.Adj u (p.getVert 6)
            ·
             have h6v:G.Adj (p.getVert 0) (p.getVert 6):=by simpa [Walk.getVert_zero] using h6
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 2 (e 0) (q1_3) ((e 2).symm) (h2v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 0 1 4 5 (e 0) (q1_4) (e 4) (h5v.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p4 p hp 0 1 5 6 (e 0) (q1_5) (e 5) (h6v.symm)
               ·
                by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                · exact p4 p hp 0 1 6 5 (e 0) (q1_6) ((e 5).symm) (h5v.symm)
                ·
                 by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                 · exact p4 p hp 0 1 7 6 (e 0) (q1_7) ((e 6).symm) (h6v.symm)
                 ·
                  by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                  · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                  ·
                   by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                   · exact p4 p hp 0 2 1 9 (h2v) ((e 1).symm) (q1_9) (h9v.symm)
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 0 2 3 4 5 6 7 8 9 ((e 0).symm) (h2v) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) hneg).elim
            ·
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 2 (e 0) (q1_3) ((e 2).symm) (h2v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 0 1 4 5 (e 0) (q1_4) (e 4) (h5v.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p4 p hp 0 2 1 5 (h2v) ((e 1).symm) (q1_5) (h5v.symm)
               ·
                by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                · exact p4 p hp 0 1 6 5 (e 0) (q1_6) ((e 5).symm) (h5v.symm)
                ·
                 by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                 · exact p8 p hp 0 1 7 6 5 4 3 2 (e 0) (q1_7) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) (h2v.symm)
                 ·
                  by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                  · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                  ·
                   by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                   · exact p4 p hp 0 2 1 9 (h2v) ((e 1).symm) (q1_9) (h9v.symm)
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 0 2 3 4 5 6 7 8 9 ((e 0).symm) (h2v) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) hneg).elim
           ·
            by_cases h6:G.Adj u (p.getVert 6)
            ·
             have h6v:G.Adj (p.getVert 0) (p.getVert 6):=by simpa [Walk.getVert_zero] using h6
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 2 (e 0) (q1_3) ((e 2).symm) (h2v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 1 2 3 4 (e 1) (e 2) (e 3) (q1_4.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p4 p hp 0 1 5 6 (e 0) (q1_5) (e 5) (h6v.symm)
               ·
                by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                · exact p4 p hp 0 2 1 6 (h2v) ((e 1).symm) (q1_6) (h6v.symm)
                ·
                 by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                 · exact p4 p hp 0 1 7 6 (e 0) (q1_7) ((e 6).symm) (h6v.symm)
                 ·
                  by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                  · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                  ·
                   by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                   · exact p4 p hp 0 2 1 9 (h2v) ((e 1).symm) (q1_9) (h9v.symm)
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 0 2 3 4 5 6 7 8 9 ((e 0).symm) (h2v) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) hneg).elim
            ·
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 2 (e 0) (q1_3) ((e 2).symm) (h2v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 1 2 3 4 (e 1) (e 2) (e 3) (q1_4.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p8 p hp 0 2 1 5 6 7 8 9 (h2v) ((e 1).symm) (q1_5) (e 5) (e 6) (e 7) (e 8) (h9v.symm)
               ·
                by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                · exact p8 p hp 0 1 7 6 5 4 3 2 (e 0) (q1_7) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) (h2v.symm)
                ·
                 by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                 · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                 ·
                  by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                  · exact p4 p hp 0 2 1 9 (h2v) ((e 1).symm) (q1_9) (h9v.symm)
                  ·
                   by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                   ·
                    by_cases q8_1:G.Adj (p.getVert 8) (p.getVert 1)
                    · exact p4 p hp 0 1 8 9 (e 0) (q8_1.symm) (e 8) (h9v.symm)
                    ·
                     by_cases q8_2:G.Adj (p.getVert 8) (p.getVert 2)
                     · exact p4 p hp 0 2 8 9 (h2v) (q8_2.symm) (e 8) (h9v.symm)
                     ·
                      by_cases q8_3:G.Adj (p.getVert 8) (p.getVert 3)
                      · exact p8 p hp 0 1 6 5 4 3 8 9 (e 0) (q1_6) ((e 5).symm) ((e 4).symm) ((e 3).symm) (q8_3.symm) (e 8) (h9v.symm)
                      ·
                       by_cases q8_4:G.Adj (p.getVert 8) (p.getVert 4)
                       · exact p8 p hp 0 1 6 7 8 4 3 2 (e 0) (q1_6) (e 6) (e 7) ((q8_4.symm).symm) ((e 3).symm) ((e 2).symm) (h2v.symm)
                       ·
                        by_cases q8_5:G.Adj (p.getVert 8) (p.getVert 5)
                        · exact p4 p hp 5 6 7 8 (e 5) (e 6) (e 7) ((q8_5.symm).symm)
                        ·
                         by_cases q8_6:G.Adj (p.getVert 8) (p.getVert 6)
                         · exact p8 p hp 0 2 3 4 5 6 8 9 (h2v) (e 2) (e 3) (e 4) (e 5) (q8_6.symm) (e 8) (h9v.symm)
                         ·
                          have hneg:=neg_assemble p 8 7 9 (Or.inl (fun h=>h8 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q8_1) (Or.inl q8_2) (Or.inl q8_3) (Or.inl q8_4) (Or.inl q8_5) (Or.inl q8_6) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
                          exact (degH p hp hmax hmin hshort hP9 7 9 8 7 6 5 4 3 2 1 0 9 ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h9v) hneg).elim
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 0 2 3 4 5 6 7 8 9 ((e 0).symm) (h2v) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) hneg).elim
        ·
         by_cases h4:G.Adj u (p.getVert 4)
         ·
          have h4v:G.Adj (p.getVert 0) (p.getVert 4):=by simpa [Walk.getVert_zero] using h4
          by_cases h6:G.Adj u (p.getVert 6)
          · exact (hdiff2 ⟨4,by omega,h4,by simpa [show (4+2)=6 by decide] using h6⟩).elim
          ·
           by_cases h5:G.Adj u (p.getVert 5)
           ·
            have h5v:G.Adj (p.getVert 0) (p.getVert 5):=by simpa [Walk.getVert_zero] using h5
            by_cases h8:G.Adj u (p.getVert 8)
            ·
             have h8v:G.Adj (p.getVert 0) (p.getVert 8):=by simpa [Walk.getVert_zero] using h8
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 4 (e 0) (q1_3) (e 3) (h4v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 0 1 4 5 (e 0) (q1_4) (e 4) (h5v.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p4 p hp 0 1 5 4 (e 0) (q1_5) ((e 4).symm) (h4v.symm)
               ·
                by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                · exact p4 p hp 0 1 6 5 (e 0) (q1_6) ((e 5).symm) (h5v.symm)
                ·
                 by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                 · exact p4 p hp 0 1 7 8 (e 0) (q1_7) (e 7) (h8v.symm)
                 ·
                  by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                  · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                  ·
                   by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                   · exact p4 p hp 0 1 9 8 (e 0) (q1_9) ((e 8).symm) (h8v.symm)
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 2 3 4 0 5 6 7 8 9 (e 1) (e 2) (e 3) (h4v.symm) (h5v) (e 5) (e 6) (e 7) (e 8) hneg).elim
            ·
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 4 (e 0) (q1_3) (e 3) (h4v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 0 1 4 5 (e 0) (q1_4) (e 4) (h5v.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p4 p hp 0 1 5 4 (e 0) (q1_5) ((e 4).symm) (h4v.symm)
               ·
                by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                · exact p4 p hp 0 1 6 5 (e 0) (q1_6) ((e 5).symm) (h5v.symm)
                ·
                 by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                 · exact p8 p hp 0 4 3 2 1 7 6 5 (h4v) ((e 3).symm) ((e 2).symm) ((e 1).symm) (q1_7) ((e 6).symm) ((e 5).symm) (h5v.symm)
                 ·
                  by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                  · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                  ·
                   by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                   · exact p8 p hp 0 1 9 8 7 6 5 4 (e 0) (q1_9) ((e 8).symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) (h4v.symm)
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 2 3 4 0 5 6 7 8 9 (e 1) (e 2) (e 3) (h4v.symm) (h5v) (e 5) (e 6) (e 7) (e 8) hneg).elim
           ·
            by_cases h8:G.Adj u (p.getVert 8)
            ·
             have h8v:G.Adj (p.getVert 0) (p.getVert 8):=by simpa [Walk.getVert_zero] using h8
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p4 p hp 0 1 3 4 (e 0) (q1_3) (e 3) (h4v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 1 2 3 4 (e 1) (e 2) (e 3) (q1_4.symm)
              ·
               by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
               · exact p4 p hp 0 1 5 4 (e 0) (q1_5) ((e 4).symm) (h4v.symm)
               ·
                by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                · exact p8 p hp 0 4 3 2 1 6 7 8 (h4v) ((e 3).symm) ((e 2).symm) ((e 1).symm) (q1_6) (e 6) (e 7) (h8v.symm)
                ·
                 by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                 · exact p4 p hp 0 1 7 8 (e 0) (q1_7) (e 7) (h8v.symm)
                 ·
                  by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                  · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                  ·
                   by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                   · exact p4 p hp 0 1 9 8 (e 0) (q1_9) ((e 8).symm) (h8v.symm)
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 2 3 4 5 6 7 8 0 9 (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (h8v.symm) (h9v) hneg).elim
            ·
             by_cases q3_1:G.Adj (p.getVert 3) (p.getVert 1)
             · exact p4 p hp 0 1 3 4 (e 0) (q3_1.symm) (e 3) (h4v.symm)
             ·
              by_cases q3_5:G.Adj (p.getVert 3) (p.getVert 5)
              · exact p8 p hp 0 4 3 5 6 7 8 9 (h4v) ((e 3).symm) (q3_5) (e 5) (e 6) (e 7) (e 8) (h9v.symm)
              ·
               by_cases q3_6:G.Adj (p.getVert 3) (p.getVert 6)
               · exact p4 p hp 3 4 5 6 (e 3) (e 4) (e 5) (q3_6.symm)
               ·
                by_cases q3_7:G.Adj (p.getVert 3) (p.getVert 7)
                · exact p8 p hp 0 1 2 3 7 6 5 4 (e 0) (e 1) (e 2) (q3_7) ((e 6).symm) ((e 5).symm) ((e 4).symm) (h4v.symm)
                ·
                 by_cases q3_9:G.Adj (p.getVert 3) (p.getVert 9)
                 · exact p4 p hp 0 4 3 9 (h4v) ((e 3).symm) (q3_9) (h9v.symm)
                 ·
                  by_cases q3_8:G.Adj (p.getVert 3) (p.getVert 8)
                  ·
                   by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
                   · exact p4 p hp 0 1 3 4 (e 0) (q1_3) (e 3) (h4v.symm)
                   ·
                    by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
                    · exact p4 p hp 1 2 3 4 (e 1) (e 2) (e 3) (q1_4.symm)
                    ·
                     by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
                     · exact p4 p hp 0 1 5 4 (e 0) (q1_5) ((e 4).symm) (h4v.symm)
                     ·
                      by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                      · exact p8 p hp 0 1 6 5 4 3 8 9 (e 0) (q1_6) ((e 5).symm) ((e 4).symm) ((e 3).symm) (q3_8) (e 8) (h9v.symm)
                      ·
                       by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
                       · exact p8 p hp 0 4 3 2 1 7 8 9 (h4v) ((e 3).symm) ((e 2).symm) ((e 1).symm) (q1_7) (e 7) (e 8) (h9v.symm)
                       ·
                        by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                        · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                        ·
                         by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                         · exact p8 p hp 0 1 9 8 7 6 5 4 (e 0) (q1_9) ((e 8).symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) (h4v.symm)
                         ·
                          have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                          exact (degH p hp hmax hmin hshort hP9 0 2 1 2 3 8 7 6 5 4 0 9 (e 1) (e 2) (q3_8) ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) (h4v.symm) (h9v) hneg).elim
                  ·
                   have hneg:=neg_assemble p 3 2 4 (Or.inl (fun h=>hno3 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q3_1) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q3_5) (Or.inl q3_6) (Or.inl q3_7) (Or.inl q3_8) (Or.inl q3_9)
                   exact (degH p hp hmax hmin hshort hP9 2 4 3 2 1 0 4 5 6 7 8 9 ((e 2).symm) ((e 1).symm) ((e 0).symm) (h4v) (e 4) (e 5) (e 6) (e 7) (e 8) hneg).elim
         ·
          by_cases h5:G.Adj u (p.getVert 5)
          ·
           have h5v:G.Adj (p.getVert 0) (p.getVert 5):=by simpa [Walk.getVert_zero] using h5
           by_cases h6:G.Adj u (p.getVert 6)
           ·
            have h6v:G.Adj (p.getVert 0) (p.getVert 6):=by simpa [Walk.getVert_zero] using h6
            by_cases h8:G.Adj u (p.getVert 8)
            · exact (hdiff2 ⟨6,by omega,h6,by simpa [show (6+2)=8 by decide] using h8⟩).elim
            ·
             by_cases q8_1:G.Adj (p.getVert 8) (p.getVert 1)
             · exact p4 p hp 0 1 8 9 (e 0) (q8_1.symm) (e 8) (h9v.symm)
             ·
              by_cases q8_2:G.Adj (p.getVert 8) (p.getVert 2)
              · exact p8 p hp 0 5 4 3 2 8 7 6 (h5v) ((e 4).symm) ((e 3).symm) ((e 2).symm) (q8_2.symm) ((e 7).symm) ((e 6).symm) (h6v.symm)
              ·
               by_cases q8_3:G.Adj (p.getVert 8) (p.getVert 3)
               · exact p8 p hp 0 1 2 3 8 7 6 5 (e 0) (e 1) (e 2) (q8_3.symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) (h5v.symm)
               ·
                by_cases q8_4:G.Adj (p.getVert 8) (p.getVert 4)
                · exact p8 p hp 0 1 2 3 4 8 7 6 (e 0) (e 1) (e 2) (e 3) (q8_4.symm) ((e 7).symm) ((e 6).symm) (h6v.symm)
                ·
                 by_cases q8_5:G.Adj (p.getVert 8) (p.getVert 5)
                 · exact p4 p hp 0 5 8 9 (h5v) (q8_5.symm) (e 8) (h9v.symm)
                 ·
                  by_cases q8_6:G.Adj (p.getVert 8) (p.getVert 6)
                  · exact p4 p hp 0 6 8 9 (h6v) (q8_6.symm) (e 8) (h9v.symm)
                  ·
                   have hneg:=neg_assemble p 8 7 9 (Or.inl (fun h=>h8 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q8_1) (Or.inl q8_2) (Or.inl q8_3) (Or.inl q8_4) (Or.inl q8_5) (Or.inl q8_6) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
                   exact (degH p hp hmax hmin hshort hP9 7 9 8 7 6 5 4 3 2 1 0 9 ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h9v) hneg).elim
           ·
            by_cases h8:G.Adj u (p.getVert 8)
            ·
             have h8v:G.Adj (p.getVert 0) (p.getVert 8):=by simpa [Walk.getVert_zero] using h8
             by_cases q4_1:G.Adj (p.getVert 4) (p.getVert 1)
             · exact p4 p hp 0 1 4 5 (e 0) (q4_1.symm) (e 4) (h5v.symm)
             ·
              by_cases q4_2:G.Adj (p.getVert 4) (p.getVert 2)
              · exact p8 p hp 0 1 2 4 5 6 7 8 (e 0) (e 1) (q4_2.symm) (e 4) (e 5) (e 6) (e 7) (h8v.symm)
              ·
               by_cases q4_6:G.Adj (p.getVert 4) (p.getVert 6)
               · exact p8 p hp 0 1 2 3 4 6 7 8 (e 0) (e 1) (e 2) (e 3) (q4_6) (e 6) (e 7) (h8v.symm)
               ·
                by_cases q4_7:G.Adj (p.getVert 4) (p.getVert 7)
                · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) (q4_7.symm)
                ·
                 by_cases q4_8:G.Adj (p.getVert 4) (p.getVert 8)
                 · exact p4 p hp 0 5 4 8 (h5v) ((e 4).symm) (q4_8) (h8v.symm)
                 ·
                  by_cases q4_9:G.Adj (p.getVert 4) (p.getVert 9)
                  · exact p4 p hp 0 5 4 9 (h5v) ((e 4).symm) (q4_9) (h9v.symm)
                  ·
                   have hneg:=neg_assemble p 4 3 5 (Or.inl (fun h=>h4 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q4_1) (Or.inl q4_2) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q4_6) (Or.inl q4_7) (Or.inl q4_8) (Or.inl q4_9)
                   exact (degH p hp hmax hmin hshort hP9 3 5 4 3 2 1 0 5 6 7 8 9 ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h5v) (e 5) (e 6) (e 7) (e 8) hneg).elim
            ·
             by_cases q4_1:G.Adj (p.getVert 4) (p.getVert 1)
             · exact p4 p hp 0 1 4 5 (e 0) (q4_1.symm) (e 4) (h5v.symm)
             ·
              by_cases q4_7:G.Adj (p.getVert 4) (p.getVert 7)
              · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) (q4_7.symm)
              ·
               by_cases q4_9:G.Adj (p.getVert 4) (p.getVert 9)
               · exact p4 p hp 0 5 4 9 (h5v) ((e 4).symm) (q4_9) (h9v.symm)
               ·
                by_cases q4_2:G.Adj (p.getVert 4) (p.getVert 2)
                ·
                 by_cases q3_1:G.Adj (p.getVert 3) (p.getVert 1)
                 · exact p4 p hp 1 2 4 3 (e 1) (q4_2.symm) ((e 3).symm) ((q3_1.symm).symm)
                 ·
                  by_cases q3_5:G.Adj (p.getVert 3) (p.getVert 5)
                  · exact p4 p hp 2 3 5 4 (e 2) (q3_5) ((e 4).symm) ((q4_2.symm).symm)
                  ·
                   by_cases q3_6:G.Adj (p.getVert 3) (p.getVert 6)
                   · exact p4 p hp 3 4 5 6 (e 3) (e 4) (e 5) (q3_6.symm)
                   ·
                    by_cases q3_7:G.Adj (p.getVert 3) (p.getVert 7)
                    · exact p8 p hp 0 1 2 4 3 7 6 5 (e 0) (e 1) (q4_2.symm) ((e 3).symm) (q3_7) ((e 6).symm) ((e 5).symm) (h5v.symm)
                    ·
                     by_cases q3_8:G.Adj (p.getVert 3) (p.getVert 8)
                     · exact p8 p hp 0 1 2 3 8 7 6 5 (e 0) (e 1) (e 2) (q3_8) ((e 7).symm) ((e 6).symm) ((e 5).symm) (h5v.symm)
                     ·
                      by_cases q3_9:G.Adj (p.getVert 3) (p.getVert 9)
                      · exact p8 p hp 2 3 9 8 7 6 5 4 (e 2) (q3_9) ((e 8).symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((q4_2.symm).symm)
                      ·
                       have hneg:=neg_assemble p 3 2 4 (Or.inl (fun h=>hno3 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q3_1) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q3_5) (Or.inl q3_6) (Or.inl q3_7) (Or.inl q3_8) (Or.inl q3_9)
                       exact (degH p hp hmax hmin hshort hP9 2 4 3 4 2 1 0 5 6 7 8 9 (e 3) ((q4_2.symm).symm) ((e 1).symm) ((e 0).symm) (h5v) (e 5) (e 6) (e 7) (e 8) hneg).elim
                ·
                 by_cases q4_6:G.Adj (p.getVert 4) (p.getVert 6)
                 ·
                  by_cases q8_1:G.Adj (p.getVert 8) (p.getVert 1)
                  · exact p4 p hp 0 1 8 9 (e 0) (q8_1.symm) (e 8) (h9v.symm)
                  ·
                   by_cases q8_2:G.Adj (p.getVert 8) (p.getVert 2)
                   · exact p8 p hp 0 1 2 8 7 6 4 5 (e 0) (e 1) (q8_2.symm) ((e 7).symm) ((e 6).symm) (q4_6.symm) (e 4) (h5v.symm)
                   ·
                    by_cases q8_3:G.Adj (p.getVert 8) (p.getVert 3)
                    · exact p8 p hp 0 1 2 3 8 7 6 5 (e 0) (e 1) (e 2) (q8_3.symm) ((e 7).symm) ((e 6).symm) ((e 5).symm) (h5v.symm)
                    ·
                     by_cases q8_4:G.Adj (p.getVert 8) (p.getVert 4)
                     · exact p4 p hp 4 6 7 8 (q4_6) (e 6) (e 7) ((q8_4.symm).symm)
                     ·
                      by_cases q8_5:G.Adj (p.getVert 8) (p.getVert 5)
                      · exact p4 p hp 0 5 8 9 (h5v) (q8_5.symm) (e 8) (h9v.symm)
                      ·
                       by_cases q8_6:G.Adj (p.getVert 8) (p.getVert 6)
                       · exact p8 p hp 0 1 2 3 4 6 8 9 (e 0) (e 1) (e 2) (e 3) (q4_6) (q8_6.symm) (e 8) (h9v.symm)
                       ·
                        have hneg:=neg_assemble p 8 7 9 (Or.inl (fun h=>h8 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q8_1) (Or.inl q8_2) (Or.inl q8_3) (Or.inl q8_4) (Or.inl q8_5) (Or.inl q8_6) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
                        exact (degH p hp hmax hmin hshort hP9 7 9 8 7 6 5 4 3 2 1 0 9 ((e 7).symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h9v) hneg).elim
                 ·
                  by_cases q4_8:G.Adj (p.getVert 4) (p.getVert 8)
                  ·
                   by_cases q7_1:G.Adj (p.getVert 7) (p.getVert 1)
                   · exact p8 p hp 0 1 7 6 5 4 8 9 (e 0) (q7_1.symm) ((e 6).symm) ((e 5).symm) ((e 4).symm) (q4_8) (e 8) (h9v.symm)
                   ·
                    by_cases q7_2:G.Adj (p.getVert 7) (p.getVert 2)
                    · exact p8 p hp 0 5 4 3 2 7 8 9 (h5v) ((e 4).symm) ((e 3).symm) ((e 2).symm) (q7_2.symm) (e 7) (e 8) (h9v.symm)
                    ·
                     by_cases q7_3:G.Adj (p.getVert 7) (p.getVert 3)
                     · exact p4 p hp 3 4 8 7 (e 3) (q4_8) ((e 7).symm) ((q7_3.symm).symm)
                     ·
                      by_cases q7_4:G.Adj (p.getVert 7) (p.getVert 4)
                      · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) ((q7_4.symm).symm)
                      ·
                       by_cases q7_5:G.Adj (p.getVert 7) (p.getVert 5)
                       · exact p4 p hp 4 5 7 8 (e 4) (q7_5.symm) (e 7) (q4_8.symm)
                       ·
                        by_cases q7_9:G.Adj (p.getVert 7) (p.getVert 9)
                        · exact p8 p hp 0 1 2 3 4 8 7 9 (e 0) (e 1) (e 2) (e 3) (q4_8) ((e 7).symm) (q7_9) (h9v.symm)
                        ·
                         have hneg:=neg_assemble p 7 6 8 (Or.inl (fun h=>hno7 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q7_1) (Or.inl q7_2) (Or.inl q7_3) (Or.inl q7_4) (Or.inl q7_5) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q7_9)
                         exact (degH p hp hmax hmin hshort hP9 6 8 7 6 5 0 1 2 3 4 8 9 ((e 6).symm) ((e 5).symm) (h5v.symm) (e 0) (e 1) (e 2) (e 3) (q4_8) (e 8) hneg).elim
                  ·
                   have hneg:=neg_assemble p 4 3 5 (Or.inl (fun h=>h4 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q4_1) (Or.inl q4_2) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q4_6) (Or.inl q4_7) (Or.inl q4_8) (Or.inl q4_9)
                   exact (degH p hp hmax hmin hshort hP9 3 5 4 3 2 1 0 5 6 7 8 9 ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h5v) (e 5) (e 6) (e 7) (e 8) hneg).elim
          ·
           by_cases h6:G.Adj u (p.getVert 6)
           ·
            have h6v:G.Adj (p.getVert 0) (p.getVert 6):=by simpa [Walk.getVert_zero] using h6
            by_cases h8:G.Adj u (p.getVert 8)
            · exact (hdiff2 ⟨6,by omega,h6,by simpa [show (6+2)=8 by decide] using h8⟩).elim
            ·
             by_cases q5_1:G.Adj (p.getVert 5) (p.getVert 1)
             · exact p4 p hp 0 1 5 6 (e 0) (q5_1.symm) (e 5) (h6v.symm)
             ·
              by_cases q5_2:G.Adj (p.getVert 5) (p.getVert 2)
              · exact p4 p hp 2 3 4 5 (e 2) (e 3) (e 4) ((q5_2.symm).symm)
              ·
               by_cases q5_7:G.Adj (p.getVert 5) (p.getVert 7)
               · exact p8 p hp 0 1 2 3 4 5 7 6 (e 0) (e 1) (e 2) (e 3) (e 4) (q5_7) ((e 6).symm) (h6v.symm)
               ·
                by_cases q5_8:G.Adj (p.getVert 5) (p.getVert 8)
                · exact p4 p hp 5 6 7 8 (e 5) (e 6) (e 7) (q5_8.symm)
                ·
                 by_cases q5_9:G.Adj (p.getVert 5) (p.getVert 9)
                 · exact p4 p hp 0 6 5 9 (h6v) ((e 5).symm) (q5_9) (h9v.symm)
                 ·
                  by_cases q5_3:G.Adj (p.getVert 5) (p.getVert 3)
                  ·
                   by_cases q4_1:G.Adj (p.getVert 4) (p.getVert 1)
                   · exact p4 p hp 1 2 3 4 (e 1) (e 2) (e 3) ((q4_1.symm).symm)
                   ·
                    by_cases q4_2:G.Adj (p.getVert 4) (p.getVert 2)
                    · exact p4 p hp 2 3 5 4 (e 2) (q5_3.symm) ((e 4).symm) ((q4_2.symm).symm)
                    ·
                     by_cases q4_6:G.Adj (p.getVert 4) (p.getVert 6)
                     · exact p4 p hp 3 4 6 5 (e 3) (q4_6) ((e 5).symm) ((q5_3.symm).symm)
                     ·
                      by_cases q4_7:G.Adj (p.getVert 4) (p.getVert 7)
                      · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) (q4_7.symm)
                      ·
                       by_cases q4_8:G.Adj (p.getVert 4) (p.getVert 8)
                       · exact p8 p hp 0 1 2 3 4 8 7 6 (e 0) (e 1) (e 2) (e 3) (q4_8) ((e 7).symm) ((e 6).symm) (h6v.symm)
                       ·
                        by_cases q4_9:G.Adj (p.getVert 4) (p.getVert 9)
                        ·
                         by_cases q8_1:G.Adj (p.getVert 8) (p.getVert 1)
                         · exact p4 p hp 0 1 8 9 (e 0) (q8_1.symm) (e 8) (h9v.symm)
                         ·
                          by_cases q8_2:G.Adj (p.getVert 8) (p.getVert 2)
                          · exact p8 p hp 0 1 2 8 9 4 5 6 (e 0) (e 1) (q8_2.symm) (e 8) (q4_9.symm) (e 4) (e 5) (h6v.symm)
                          ·
                           by_cases q8_3:G.Adj (p.getVert 8) (p.getVert 3)
                           · exact p4 p hp 3 4 9 8 (e 3) (q4_9) ((e 8).symm) ((q8_3.symm).symm)
                           ·
                            by_cases q8_4:G.Adj (p.getVert 8) (p.getVert 4)
                            · exact p8 p hp 0 1 2 3 4 8 7 6 (e 0) (e 1) (e 2) (e 3) (q8_4.symm) ((e 7).symm) ((e 6).symm) (h6v.symm)
                            ·
                             by_cases q8_5:G.Adj (p.getVert 8) (p.getVert 5)
                             · exact p4 p hp 5 6 7 8 (e 5) (e 6) (e 7) ((q8_5.symm).symm)
                             ·
                              by_cases q8_6:G.Adj (p.getVert 8) (p.getVert 6)
                              · exact p4 p hp 0 6 8 9 (h6v) (q8_6.symm) (e 8) (h9v.symm)
                              ·
                               have hneg:=neg_assemble p 8 7 9 (Or.inl (fun h=>h8 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q8_1) (Or.inl q8_2) (Or.inl q8_3) (Or.inl q8_4) (Or.inl q8_5) (Or.inl q8_6) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
                               exact (degH p hp hmax hmin hshort hP9 7 9 8 7 6 0 1 2 3 5 4 9 ((e 7).symm) ((e 6).symm) (h6v.symm) (e 0) (e 1) (e 2) (q5_3.symm) ((e 4).symm) (q4_9) hneg).elim
                        ·
                         have hneg:=neg_assemble p 4 3 5 (Or.inl (fun h=>h4 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q4_1) (Or.inl q4_2) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q4_6) (Or.inl q4_7) (Or.inl q4_8) (Or.inl q4_9)
                         exact (degH p hp hmax hmin hshort hP9 3 5 4 5 3 2 1 0 6 7 8 9 (e 4) ((q5_3.symm).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h6v) (e 6) (e 7) (e 8) hneg).elim
                  ·
                   have hneg:=neg_assemble p 5 4 6 (Or.inl (fun h=>h5 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q5_1) (Or.inl q5_2) (Or.inl q5_3) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q5_7) (Or.inl q5_8) (Or.inl q5_9)
                   exact (degH p hp hmax hmin hshort hP9 4 6 5 4 3 2 1 0 6 7 8 9 ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h6v) (e 6) (e 7) (e 8) hneg).elim
           ·
            by_cases h8:G.Adj u (p.getVert 8)
            ·
             have h8v:G.Adj (p.getVert 0) (p.getVert 8):=by simpa [Walk.getVert_zero] using h8
             by_cases q1_3:G.Adj (p.getVert 1) (p.getVert 3)
             · exact p8 p hp 0 1 3 4 5 6 7 8 (e 0) (q1_3) (e 3) (e 4) (e 5) (e 6) (e 7) (h8v.symm)
             ·
              by_cases q1_4:G.Adj (p.getVert 1) (p.getVert 4)
              · exact p4 p hp 1 2 3 4 (e 1) (e 2) (e 3) (q1_4.symm)
              ·
               by_cases q1_7:G.Adj (p.getVert 1) (p.getVert 7)
               · exact p4 p hp 0 1 7 8 (e 0) (q1_7) (e 7) (h8v.symm)
               ·
                by_cases q1_8:G.Adj (p.getVert 1) (p.getVert 8)
                · exact p4 p hp 0 1 8 9 (e 0) (q1_8) (e 8) (h9v.symm)
                ·
                 by_cases q1_9:G.Adj (p.getVert 1) (p.getVert 9)
                 · exact p4 p hp 0 1 9 8 (e 0) (q1_9) ((e 8).symm) (h8v.symm)
                 ·
                  by_cases q1_5:G.Adj (p.getVert 1) (p.getVert 5)
                  ·
                   by_cases q7_1:G.Adj (p.getVert 7) (p.getVert 1)
                   · exact p4 p hp 0 1 7 8 (e 0) (q7_1.symm) (e 7) (h8v.symm)
                   ·
                    by_cases q7_2:G.Adj (p.getVert 7) (p.getVert 2)
                    · exact p8 p hp 0 1 5 4 3 2 7 8 (e 0) (q1_5) ((e 4).symm) ((e 3).symm) ((e 2).symm) (q7_2.symm) (e 7) (h8v.symm)
                    ·
                     by_cases q7_3:G.Adj (p.getVert 7) (p.getVert 3)
                     · exact p8 p hp 0 1 5 4 3 7 8 9 (e 0) (q1_5) ((e 4).symm) ((e 3).symm) (q7_3.symm) (e 7) (e 8) (h9v.symm)
                     ·
                      by_cases q7_4:G.Adj (p.getVert 7) (p.getVert 4)
                      · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) ((q7_4.symm).symm)
                      ·
                       by_cases q7_5:G.Adj (p.getVert 7) (p.getVert 5)
                       · exact p8 p hp 0 1 2 3 4 5 7 8 (e 0) (e 1) (e 2) (e 3) (e 4) (q7_5.symm) (e 7) (h8v.symm)
                       ·
                        by_cases q7_9:G.Adj (p.getVert 7) (p.getVert 9)
                        · exact p4 p hp 0 8 7 9 (h8v) ((e 7).symm) (q7_9) (h9v.symm)
                        ·
                         have hneg:=neg_assemble p 7 6 8 (Or.inl (fun h=>hno7 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q7_1) (Or.inl q7_2) (Or.inl q7_3) (Or.inl q7_4) (Or.inl q7_5) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q7_9)
                         exact (degH p hp hmax hmin hshort hP9 6 8 7 6 5 4 3 2 1 0 8 9 ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h8v) (e 8) hneg).elim
                  ·
                   by_cases q1_6:G.Adj (p.getVert 1) (p.getVert 6)
                   ·
                    by_cases q7_1:G.Adj (p.getVert 7) (p.getVert 1)
                    · exact p4 p hp 0 1 7 8 (e 0) (q7_1.symm) (e 7) (h8v.symm)
                    ·
                     by_cases q7_2:G.Adj (p.getVert 7) (p.getVert 2)
                     · exact p4 p hp 1 2 7 6 (e 1) (q7_2.symm) ((e 6).symm) (q1_6.symm)
                     ·
                      by_cases q7_3:G.Adj (p.getVert 7) (p.getVert 3)
                      · exact p8 p hp 0 1 6 5 4 3 7 8 (e 0) (q1_6) ((e 5).symm) ((e 4).symm) ((e 3).symm) (q7_3.symm) (e 7) (h8v.symm)
                      ·
                       by_cases q7_4:G.Adj (p.getVert 7) (p.getVert 4)
                       · exact p4 p hp 4 5 6 7 (e 4) (e 5) (e 6) ((q7_4.symm).symm)
                       ·
                        by_cases q7_5:G.Adj (p.getVert 7) (p.getVert 5)
                        · exact p8 p hp 0 1 2 3 4 5 7 8 (e 0) (e 1) (e 2) (e 3) (e 4) (q7_5.symm) (e 7) (h8v.symm)
                        ·
                         by_cases q7_9:G.Adj (p.getVert 7) (p.getVert 9)
                         · exact p4 p hp 0 8 7 9 (h8v) ((e 7).symm) (q7_9) (h9v.symm)
                         ·
                          have hneg:=neg_assemble p 7 6 8 (Or.inl (fun h=>hno7 (by simpa [Walk.getVert_zero] using h.symm))) (Or.inl q7_1) (Or.inl q7_2) (Or.inl q7_3) (Or.inl q7_4) (Or.inl q7_5) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q7_9)
                          exact (degH p hp hmax hmin hshort hP9 6 8 7 6 5 4 3 2 1 0 8 9 ((e 6).symm) ((e 5).symm) ((e 4).symm) ((e 3).symm) ((e 2).symm) ((e 1).symm) ((e 0).symm) (h8v) (e 8) hneg).elim
                   ·
                    have hneg:=neg_assemble p 1 0 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl q1_3) (Or.inl q1_4) (Or.inl q1_5) (Or.inl q1_6) (Or.inl q1_7) (Or.inl q1_8) (Or.inl q1_9)
                    exact (degH p hp hmax hmin hshort hP9 0 2 1 2 3 4 5 6 7 8 0 9 (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (h8v.symm) (h9v) hneg).elim
            ·
             have hsubU:nbh G u⊆({p.getVert 1,p.getVert 9}:Finset V):=by
              intro x hx
              have hxadj:G.Adj u x:=(mNb G u x).mp hx
              obtain ⟨n,hn1,hnle,hn⟩:=idx hxadj
              have hdis:n=1\/n=2\/n=3\/n=4\/n=5\/n=6\/n=7\/n=8\/n=9:=by omega
              rcases hdis with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact Finset.mem_insert.mpr (Or.inl hn.symm)
              · exact (h2 (hn.symm▸hxadj)).elim
              · exact (hno3 (hn.symm▸hxadj)).elim
              · exact (h4 (hn.symm▸hxadj)).elim
              · exact (h5 (hn.symm▸hxadj)).elim
              · exact (h6 (hn.symm▸hxadj)).elim
              · exact (hno7 (hn.symm▸hxadj)).elim
              · exact (h8 (hn.symm▸hxadj)).elim
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hn.symm))
             exact (fewN hdeg_u hsubU).elim
set_option maxHeartbeats 2000000 in
private lemma subAdd (a b:Fin 11):a+(b-a)=b:=by revert a b; decide
set_option maxHeartbeats 2000000 in
private lemma neShift (i n:Fin 11) (hn:n≠0):i≠i+n:=by revert i n hn; decide
set_option maxHeartbeats 2000000 in
private lemma addCancel (i x y:Fin 11) (h:i+x=i+y):x=y:=by revert i x y h; decide
set_option maxHeartbeats 2000000 in
private lemma cycShift (i:Fin 11):(i+9)+2=i/\(i+6)+5=i/\(i+8)+3=i /\
    (i+7)+4=i/\(i+10)+1=i/\(i+10)+2=i+1:=by revert i; decide
set_option maxHeartbeats 2000000 in
@[simp] private lemma addF (i n m:Fin 11):(i+n)+m=i+(n+m):=by revert i n m; decide
set_option maxHeartbeats 8000000 in
private lemma good3 (a b c:Fin 11)
    (h:a != b && a != c && b != c && a+1 != b && b+1 != a && a+1 != c && c+1 != a &&
      b+1 != c && c+1 != b) :
    let L:=(List.finRange 11).filter fun i=>i != a+1 && i != b+1 && i != c+1
    L.length=8/\L.Nodup /\
      (L[0]! = L[7]!+1\/L[0]! = L[7]!+2/\(L[7]! = a\/L[7]! = b\/L[7]! = c)) /\
      ∀ k:Fin 7,L[k.val+1]! = L[k.val]!+1 \/
        L[k.val+1]! = L[k.val]!+2/\(L[k.val]! = a\/L[k.val]! = b\/L[k.val]! = c):=by
  revert a b c h; decide
set_option maxHeartbeats 8000000 in
private lemma findB11 (a b c d:Fin 11)
    (h:a != b && a != c && a != d && b != c && b != d && c != d) :
    ∃ i:Fin 11,((i == a || i == b || i == c || i == d) &&
        (i+1 == a || i+1 == b || i+1 == c || i+1 == d))=true \/
      ((i == a || i == b || i == c || i == d) &&
          (i+3 == a || i+3 == b || i+3 == c || i+3 == d))=true \/
        ((i == a || i == b || i == c || i == d) && (i+2 == a || i+2 == b || i+2 == c ||
            i+2 == d) && (i+4 == a || i+4 == b || i+4 == c || i+4 == d))=true:=by
  revert a b c d h; decide
private lemma memBool {a b c d i:Fin 11} {S:Finset (Fin 11)}
    (ha:a∈S) (hb:b∈S) (hc:c∈S) (hd:d∈S)
    (h:(i == a || i == b || i == c || i == d)=true):i∈S:=by
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ((rfl|rfl)|rfl)|rfl <;> assumption
private lemma cons8 {α:Type} [Inhabited α] (o:List α) (ho:o.length=8) :
    o=[o[0]!,o[1]!,o[2]!,o[3]!,o[4]!,o[5]!,o[6]!,o[7]!]:=by
  apply List.ext_getElem
  · simp [ho]
  · intro n hn hn'
    have:n=0\/n=1\/n=2\/n=3\/n=4\/n=5\/n=6\/n=7:=by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [getElem!_pos,ho]
private lemma take3 (S:Finset (Fin 11)) (hS:3<=S.card) :
    ∃ a b c,a∈S/\b∈S/\c∈S/\a≠b/\a≠c/\b≠c:=by
  obtain ⟨t,ht,htc⟩:=Finset.exists_subset_card_eq hS
  have h3:t.card=3:=by simpa using htc
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (by omega:0<t.card)
  have hb0:(t.erase a).card=2:=by rw [Finset.card_erase_of_mem ha,h3]
  obtain ⟨b,hb⟩:=Finset.card_pos.mp (by omega:0<(t.erase a).card)
  have hb':=Finset.mem_erase.mp hb
  have hc0:((t.erase a).erase b).card=1:=by rw [Finset.card_erase_of_mem hb,hb0]
  obtain ⟨c,hc⟩:=Finset.card_pos.mp (by omega:0<((t.erase a).erase b).card)
  have hc':=Finset.mem_erase.mp hc
  have hc'':=Finset.mem_erase.mp hc'.2
  exact ⟨a,b,c,Finset.mem_of_subset ht ha,Finset.mem_of_subset ht hb'.2,
    Finset.mem_of_subset ht hc''.2,hb'.1.symm,hc''.1.symm,hc'.1.symm⟩
private lemma take4 (S:Finset (Fin 11)) (hS:4<=S.card) :
    ∃ a b c d,a∈S/\b∈S/\c∈S/\d∈S/\a≠b/\a≠c/\a≠d/\b≠c/\b≠d/\c≠d:=by
  obtain ⟨t,ht,htc⟩:=Finset.exists_subset_card_eq hS
  have h4:t.card=4:=by simpa using htc
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩:=take3 t (by omega)
  have hmemc:c∈(t.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm,Finset.mem_erase.mpr ⟨hac.symm,hc⟩⟩
  have hta:(t.erase a).card=3:=by rw [Finset.card_erase_of_mem ha,h4]
  have htb:((t.erase a).erase b).card=2:=by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),hta]
  have hd0:(((t.erase a).erase b).erase c).card=1:=by rw [Finset.card_erase_of_mem hmemc,htb]
  obtain ⟨d,hd⟩:=Finset.card_pos.mp (by omega:0<(((t.erase a).erase b).erase c).card)
  have hd1:=Finset.mem_erase.mp hd
  have hd2:=Finset.mem_erase.mp hd1.2
  have hd3:=Finset.mem_erase.mp hd2.2
  exact ⟨a,b,c,d,Finset.mem_of_subset ht ha,Finset.mem_of_subset ht hb,Finset.mem_of_subset ht hc,
    Finset.mem_of_subset ht hd3.2,hab,hac,hd3.1.symm,hbc,hd2.1.symm,hd1.1.symm⟩
private lemma longC {V:Type} (G:SimpleGraph V)
 (h:¬ ∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=10):
 ∃ (w:V) (c:G.Walk w w),c.IsCycle/\¬ c.length<=10:=by
 by_contra g; exact h fun w c hc=>by by_contra hle; exact g ⟨w,c,hc,hle⟩
theorem cyc11 {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
  (hmin:3<=G.minDegree) (hcard:Fintype.card V<=11) :
  ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 classical
 haveI:DecidableEq V:=Classical.typeDecidableEq V
 by_cases hshort:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=10
 · exact cyc10 G hmin hshort
 · obtain ⟨w,c,hc,hgt⟩:=longC G hshort
   have hlen_le:c.length<=Fintype.card V:=by
    have hsup:c.support.dropLast.toFinset.card=c.length:=by
     rw [List.toFinset_card_of_nodup hc.nodup_dropLast_support,List.length_dropLast,c.length_support]
     omega
    simpa [hsup] using Finset.card_le_univ (c.support.dropLast.toFinset)
   have hlen:c.length=11:=by omega
   have hcard11:Fintype.card V=11:=by omega
   let p:=c.take 10
   have hp:p.IsPath:=hc.isPath_take (by omega)
   have hplen:p.length=10:=by simp [p,Walk.take_length,hlen]
   let vert (i:Fin 11):V:=p.getVert i.val
   have hclose:G.Adj (p.getVert 10) (p.getVert 0):=by
    have h11:c.getVert 11=c.getVert 0:=by rw [show (11:ℕ)=c.length from hlen.symm,c.getVert_length,c.getVert_zero]
    simpa [p,Walk.take_getVert,h11] using c.adj_getVert_succ (i:=10) (by omega)
   have edge1 (i:Fin 11):G.Adj (vert i) (vert (i+1)):=by
    by_cases hi:i.val=10
    · have hi':i=10:=Fin.ext (by simpa using hi)
      have h1:i+1=0:=by apply Fin.ext; rw [hi',Fin.val_add]; omega
      simpa [vert,hi',h1] using hclose
    · have hs:(i+1).val=i.val+1:=by rw [Fin.val_add]; have:=i.isLt; omega
      simpa [vert,hs] using p.adj_getVert_succ (i:=i.val) (by have:=i.isLt; simp [hplen]; omega)
   have vert_inj {i j:Fin 11} (h:vert i=vert j):i=j:=by
    apply Fin.ext
    exact hp.getVert_injOn (by simp [Set.mem_setOf_eq,hplen]; omega)
     (by simp [Set.mem_setOf_eq,hplen]; omega) (by simpa [vert] using h)
   have vne {i j:Fin 11} (h:i≠j):vert i≠vert j:=fun e=>h (vert_inj e)
   have ndMap (o:List (Fin 11)) (ho:o.Nodup):(o.map vert).Nodup :=
    List.Nodup.map_on (fun _ _ _ _ h=>vert_inj h) ho
   have cyc4 {v0 v1 v2 v3:V} (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3)
     (h30:G.Adj v3 v0) (h02:v0≠v2) (h13:v1≠v3) :
     ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
    obtain ⟨v,w,hw,hl⟩:=e4 h01 h12 h23 h30 h02 h13
    exact ⟨2,v,w,by decide,hw,by rw [hl]; decide⟩
   have cyc8 {v0 v1 v2 v3 v4 v5 v6 v7:V} (h01:G.Adj v0 v1) (h12:G.Adj v1 v2)
     (h23:G.Adj v2 v3) (h34:G.Adj v3 v4) (h45:G.Adj v4 v5) (h56:G.Adj v5 v6)
     (h67:G.Adj v6 v7) (h70:G.Adj v7 v0)
     (hn:([v0,v1,v2,v3,v4,v5,v6,v7]:List V).Nodup) :
     ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
    obtain ⟨v,w,hw,hl⟩:=e8 h01 h12 h23 h34 h45 h56 h67 h70 hn
    exact ⟨3,v,w,by decide,hw,by rw [hl]; decide⟩
   have ndShift (i:Fin 11) (o:List (Fin 11)) (ho:o.Nodup:=by decide) :
     ((o.map (fun s=>i+s)).map vert).Nodup :=
    ndMap _ (List.Nodup.map_on (fun x _ y _ h=>addCancel i x y h) ho)
   have e1 (a b:Fin 11) (h:a+1=b:=by simpa):G.Adj (vert a) (vert b):=by simpa [h] using edge1 a
   by_cases h3:∃ i:Fin 11,G.Adj (vert i) (vert (i+3))
   · obtain ⟨i,hi⟩:=h3
     exact cyc4 (e1 i (i+1)) (e1 (i+1) (i+2)) (e1 (i+2) (i+3)) hi.symm
      (vne (neShift i 2 (by decide)))
      (vne (by simpa using neShift (i+1) 2 (by decide)))
   · by_cases h4:∃ i:Fin 11,G.Adj (vert i) (vert (i+4))
     · obtain ⟨i,hi⟩:=h4
       exact cyc8 (e1 (i+4) (i+5)) (e1 (i+5) (i+6)) (e1 (i+6) (i+7))
        (e1 (i+7) (i+8)) (e1 (i+8) (i+9)) (e1 (i+9) (i+10)) (e1 (i+10) i) hi
        (by simpa using ndShift i [4,5,6,7,8,9,10,0])
     · let A:Finset (Fin 11):=Finset.univ.filter fun i=>G.Adj (vert i) (vert (i+2))
       let B:Finset (Fin 11):=Finset.univ.filter fun i=>G.Adj (vert i) (vert (i+5))
       have chord2 (i:Fin 11) (hi:i∈A):G.Adj (vert i) (vert (i+2)):=(Finset.mem_filter.mp hi).2
       have chord5 (i:Fin 11) (hi:i∈B):G.Adj (vert i) (vert (i+5)):=(Finset.mem_filter.mp hi).2
       have memA (t:Fin 11) (ht:G.Adj (vert t) (vert (t+2))):t∈A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
       have memB (t:Fin 11) (ht:G.Adj (vert t) (vert (t+5))):t∈B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
       have cA (a b:Fin 11) (ha:a∈A) (h:a+2=b:=by simpa) :
         G.Adj (vert a) (vert b):=by simpa [h] using chord2 a ha
       have cB (a b:Fin 11) (ha:a∈B) (h:a+5=b:=by simpa) :
         G.Adj (vert a) (vert b):=by simpa [h] using chord5 a ha
       by_cases hA1:∃ i,i∈A/\i+1∈A
       · obtain ⟨i,hi,hi1⟩:=hA1
         exact cyc4 (e1 i (i+1)) (cA (i+1) (i+3) hi1) (e1 (i+2) (i+3)).symm
          (cA i (i+2) hi).symm (vne (neShift i 3 (by decide)))
          (vne (by simpa using neShift (i+1) 1 (by decide)))
       · have nocon {x} (hx:x∈A):x+1∉A:=fun h=>hA1 ⟨x,hx,h⟩
         by_cases hA3:3<=A.card
         · obtain ⟨a,b,c0,ha,hb,hc,hab,hac,hbc⟩:=take3 A hA3
           have sep {x y:Fin 11} (hx:x∈A) (hy:y∈A):x+1≠y:=fun h=>nocon hx (h▸hy)
           have bit {x y:Fin 11} (hne:x≠y):(x != y)=true:=by simpa [bne_iff_ne] using hne
           have hbits:(a != b && a != c0 && b != c0 && a+1 != b && b+1 != a && a+1 != c0 &&
             c0+1 != a && b+1 != c0 && c0+1 != b)=true:=by
            simp only [Bool.and_eq_true]
            exact ⟨⟨⟨⟨⟨⟨⟨⟨bit hab,bit hac⟩,bit hbc⟩,bit (sep ha hb)⟩,bit (sep hb ha)⟩,
             bit (sep ha hc)⟩,bit (sep hc ha)⟩,bit (sep hb hc)⟩,bit (sep hc hb)⟩
           let L:=(List.finRange 11).filter fun i=>i != a+1 && i != b+1 && i != c0+1
           obtain ⟨hlenL,hndL,hwrap,hstep⟩:=good3 a b c0 hbits
           have hlenL':L.length=8:=hlenL
           have hndL':L.Nodup:=hndL
           have hwrap':L[0]! = L[7]!+1\/L[0]! = L[7]!+2/\(L[7]! = a\/L[7]! = b\/L[7]! = c0) :=
            hwrap
           have hstep':∀ k:Fin 7,L[k.val+1]! = L[k.val]!+1 \/
             L[k.val+1]! = L[k.val]!+2/\(L[k.val]! = a\/L[k.val]! = b\/L[k.val]! = c0):=hstep
           have inA (s:Fin 11) (hs:s=a\/s=b\/s=c0):s∈A:=by rcases hs with rfl|rfl|rfl <;> assumption
           have adjAt (k:Fin 7):G.Adj (vert (L[k.val]!)) (vert (L[k.val+1]!)):=by
            rcases hstep' k with h1|⟨h2,hlab⟩
            · have h:=edge1 (L[k.val]!)
              rwa [<- h1] at h
            · have h:=chord2 (L[k.val]!) (inA _ hlab)
              rwa [<- h2] at h
           have hlast:G.Adj (vert (L[7]!)) (vert (L[0]!)):=by
            rcases hwrap' with h1|⟨h2,hlab⟩
            · have h:=edge1 (L[7]!)
              rwa [<- h1] at h
            · have h:=chord2 (L[7]!) (inA _ hlab)
              rwa [<- h2] at h
           have hnodupV:([vert (L[0]!),vert (L[1]!),vert (L[2]!),vert (L[3]!),vert (L[4]!),
             vert (L[5]!),vert (L[6]!),vert (L[7]!)]:List V).Nodup:=by
            rw [cons8 L hlenL'] at hndL'; simpa using ndMap _ hndL'
           exact cyc8 (adjAt 0) (adjAt 1) (adjAt 2) (adjAt 3) (adjAt 4) (adjAt 5) (adjAt 6) hlast hnodupV
         · by_cases hB4:4<=B.card
           · obtain ⟨a,b,c0,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩:=take4 B hB4
             have bit {x y:Fin 11} (hne:x≠y):(x != y)=true:=by simpa [bne_iff_ne] using hne
             have hbits:(a != b && a != c0 && a != d && b != c0 && b != d && c0 != d)=true:=by
              simp only [Bool.and_eq_true]
              exact ⟨⟨⟨⟨⟨bit hab,bit hac⟩,bit had⟩,bit hbc⟩,bit hbd⟩,bit hcd⟩
             obtain ⟨i,hi⟩:=findB11 a b c0 d hbits
             rcases hi with h1|h3b|hap
             · simp only [Bool.and_eq_true] at h1
               exact cyc4 (e1 i (i+1)) (cB (i+1) (i+6) (memBool ha hb hc hd h1.2))
                (e1 (i+5) (i+6)).symm (cB i (i+5) (memBool ha hb hc hd h1.1)).symm
                (vne (neShift i 6 (by decide)))
                (vne (by simpa using neShift (i+1) 4 (by decide)))
             · simp only [Bool.and_eq_true] at h3b
               exact cyc8 (e1 i (i+1)) (e1 (i+1) (i+2)) (e1 (i+2) (i+3))
                (cB (i+3) (i+8) (memBool ha hb hc hd h3b.2)) (e1 (i+7) (i+8)).symm
                (e1 (i+6) (i+7)).symm (e1 (i+5) (i+6)).symm
                (cB i (i+5) (memBool ha hb hc hd h3b.1)).symm
                (by simpa using ndShift i [0,1,2,3,8,7,6,5])
             · simp only [Bool.and_eq_true] at hap
               exact cyc8 (e1 i (i+1)) (e1 (i+1) (i+2))
                (cB (i+2) (i+7) (memBool ha hb hc hd hap.1.2)) (e1 (i+7) (i+8))
                (e1 (i+8) (i+9)) (cB (i+4) (i+9) (memBool ha hb hc hd hap.2)).symm
                (e1 (i+4) (i+5)) (cB i (i+5) (memBool ha hb hc hd hap.1.1)).symm
                (by simpa using ndShift i [0,1,2,7,8,9,4,5])
           · have ends_le (S:Finset (Fin 11)) (f:Fin 11->Fin 11) :
               (S.biUnion fun i=>({i,f i}:Finset (Fin 11))).card<=S.card*2 :=
              Finset.card_biUnion_le_card_mul _ _ 2 fun i _=>by
               calc ({i,f i}:Finset (Fin 11)).card<=({f i}:Finset _).card+1 :=
                 Finset.card_insert_le _ _
                _=2:=by simp
             have idx (x:V):∃ i:Fin 11,vert i=x:=by
              have huniv:c.support.dropLast.toFinset=Finset.univ:=by
               apply Finset.eq_univ_of_card
               rw [List.toFinset_card_of_nodup hc.nodup_dropLast_support,List.length_dropLast,
                c.length_support]; omega
              have hx:x∈c.support.dropLast:=by
               rw [<- List.mem_toFinset,huniv]
               exact Finset.mem_univ x
              obtain ⟨n,hn,hx⟩:=List.mem_iff_getElem.mp hx
              have hn11:n<11:=by rw [List.length_dropLast,c.length_support] at hn; omega
              refine ⟨⟨n,hn11⟩,?_⟩
              simp only [vert]
              rw [Walk.take_getVert,show min 10 n=n by omega,
               c.getVert_eq_support_getElem (by omega:n<=c.length),<- List.getElem_dropLast hn,hx]
             have hextra (i:Fin 11):∃ j,j≠i/\j≠i+1/\j≠i+10/\G.Adj (vert i) (vert j):=by
              have hdeg:3<=(nbh G (vert i)).card:=by simpa [G.card_neighborFinset_eq_degree] using hmin.trans (G.minDegree_le_degree (vert i))
              have hpair:=neShift (i+10) 2 (by decide)
              have hs:(i+10)+2=i+1:=(cycShift i).2.2.2.2.2
              have hne10:i+10≠i+1:=fun h=>hpair (h.trans hs.symm)
              have h2:({vert (i+10),vert (i+1)}:Finset V).card=2:=by
               have hnmem:vert (i+10)∉({vert (i+1)}:Finset V):=by simpa using vne hne10
               simp [Finset.card_insert_of_notMem hnmem,Finset.card_singleton]
              have:∃ x∈nbh G (vert i),x∉({vert (i+10),vert (i+1)}:Finset V):=by
               by_contra hnone
               have hsub:nbh G (vert i)⊆{vert (i+10),vert (i+1)}:=by
                intro x hx
                by_contra hxout
                exact hnone ⟨x,hx,hxout⟩
               have:=Finset.card_le_card hsub
               omega
              obtain ⟨x,hx,hxout⟩:=this
              obtain ⟨j,hj⟩:=idx x
              have hxadj:G.Adj (vert i) x:=(mNb G (vert i) x).mp hx
              refine ⟨j,?_,?_,?_,by simpa [hj] using hxadj⟩
              · intro h
                exact hxadj.ne ((congrArg vert h).symm.trans hj)
              · intro h
                exact hxout (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by simpa [h] using hj.symm))))
              · intro h
                exact hxout (Finset.mem_insert.mpr (Or.inl (by simpa [h] using hj.symm)))
             have cover (i:Fin 11):i∈A\/i+9∈A\/i∈B\/i+6∈B:=by
              obtain ⟨j,_,hj1,hj10,hadj⟩:=hextra i
              let d:=j-i
              have ⟨e92,e65,e83,e74,_,_⟩:=cycShift i
              have hj_add:j=i+d:=(subAdd i j).symm
              have dEq {n:ℕ} (hn:n<11) (h:d.val=n):j=i+⟨n,hn⟩:=by simpa [show d=⟨n,hn⟩ from Fin.ext (by simpa using h)] using hj_add
              have hd0:d≠0:=fun h=>hadj.ne (congrArg vert (by simpa [h] using hj_add)).symm
              have hd1:d≠1:=fun h=>hj1 (by simpa [h] using hj_add)
              have hd10:d≠10:=fun h=>hj10 (by simpa [h] using hj_add)
              have hdis:d.val=2\/d.val=3\/d.val=4\/d.val=5\/d.val=6\/d.val=7 \/
                d.val=8\/d.val=9:=by
               have:=d.isLt
               have z:d.val≠0:=fun h=>hd0 (Fin.ext h)
               have o:d.val≠1:=fun h=>hd1 (Fin.ext h)
               have t:d.val≠10:=by
                intro h
                apply hd10
                exact Fin.ext (by simpa [show (10:Fin 11).val=10 by decide] using h)
               omega
              rcases hdis with h|h|h|h|h|h|h|h
              · exact Or.inl (memA i (by simpa [dEq (by decide) h] using hadj))
              · exact (h3 ⟨i,by simpa [dEq (by decide) h] using hadj⟩).elim
              · exact (h4 ⟨i,by simpa [dEq (by decide) h] using hadj⟩).elim
              · exact Or.inr (Or.inr (Or.inl (memB i (by simpa [dEq (by decide) h] using hadj))))
              · exact Or.inr (Or.inr (Or.inr (memB (i+6) (by simpa [dEq (by decide) h,e65] using hadj.symm))))
              · exact (h4 ⟨i+7,by simpa [dEq (by decide) h,e74] using hadj.symm⟩).elim
              · exact (h3 ⟨i+8,by simpa [dEq (by decide) h,e83] using hadj.symm⟩).elim
              · exact Or.inr (Or.inl (memA (i+9) (by simpa [dEq (by decide) h,e92] using hadj.symm)))
             let cov:=(A.biUnion fun i=>({i,i+2}:Finset (Fin 11))) ∪
              (B.biUnion fun i=>({i,i+5}:Finset (Fin 11)))
             have hsub:Finset.univ⊆cov:=by
              intro i _
              rcases cover i with h|h|h|h
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_insert_self _ _⟩))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i+9,h,by simp [(cycShift i).1,Finset.mem_insert,Finset.mem_singleton]⟩))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_insert_self _ _⟩))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i+6,h,by simp [(cycShift i).2.1,Finset.mem_insert,Finset.mem_singleton]⟩))
             have:11<=cov.card:=by simpa [hcard11,Finset.card_univ] using Finset.card_le_card hsub
             have:cov.card<=2*(A.card+B.card):=by
              have hu:cov.card<=(A.biUnion fun i=>({i,i+2}:Finset (Fin 11))).card +
                (B.biUnion fun i=>({i,i+5}:Finset (Fin 11))).card:=by
               simpa [cov] using Finset.card_union_le _ _
              have hA:=ends_le A (fun i=>i+2)
              have hB:=ends_le B (fun i=>i+5)
              omega
             have:A.card<=2:=by omega
             have:B.card<=3:=by omega
             omega
private def rank (fuel free ao bit acc:Nat):Nat :=
  match fuel with
 |0=>acc
 |fuel+1 =>
    if free=0 then acc else
      let b:=lowest free
      rank fuel (free-b) ao (bit+1)
        (if Nat.land ao b=0 then acc else Nat.lor acc (Nat.shiftLeft 1 bit))
private def submask (ao free:Nat):Bool:=Nat.land ao (Nat.xor 63 free) == 0
private lemma embed_rank (free ao:Fin 64) (h:submask ao.val free.val=true) :
    embed 6 free.val (rank 6 free.val ao.val 0 0) 0=ao.val:=by
  revert free ao h; decide
private lemma rank_lt (free ao:Fin 64) (h:submask ao.val free.val=true) :
    rank 6 free.val ao.val 0 0<Nat.shiftLeft 1 (popc 6 free.val 0):=by
  revert free ao h; decide
private lemma submask_ban (ao ban:Fin 64) (h:(Nat.land ao.val ban.val == 0)=true) :
    submask ao.val (Nat.xor 63 ban.val)=true:=by
  revert ao ban h; decide
private lemma banA_lt (n:Fin 64):banA n.val<64:=by revert n; decide
private lemma banF_lt (n:Fin 64):banF n.val<64:=by revert n; decide
private lemma xor63_lt (a:Fin 64):Nat.xor 63 a.val<64:=by revert a; decide
private lemma predFe (n:Nat) (h:loopFe (n+1)=true) :
    loopFo (Nat.shiftLeft 1 (popc 6 (Nat.xor 63 (banF n)) 0)) n (Nat.xor 63 (banF n))=true ∧
      loopFe n=true:=by
  unfold loopFe foAt at h
  simpa using h
private lemma predFo (k fe free:Nat) (h:loopFo (k+1) fe free=true) :
    loopAe 64 fe (embed 6 free k 0)=true∧loopFo k fe free=true:=by
  unfold loopFo at h
  simpa using h
private lemma predAe (k fe fo:Nat) (h:loopAe (k+1) fe fo=true) :
    loopAo (Nat.shiftLeft 1 (popc 6 (Nat.xor 63 (banA k)) 0)) k fe fo (Nat.xor 63 (banA k))=true ∧
      loopAe k fe fo=true:=by
  unfold loopAe at h
  simpa using h
private lemma predAo (k ae fe fo free:Nat) (h:loopAo (k+1) ae fe fo free=true) :
    sides ae (embed 6 free k 0) fe fo=true∧loopAo k ae fe fo free=true:=by
  unfold loopAo at h
  simpa using h
private lemma predSides (i ae ao fe fo:Nat) (h:sidesFrom ae ao fe fo (i+1)=true) :
    sideAt ae ao fe fo i=true∧sidesFrom ae ao fe fo i=true:=by
  unfold sidesFrom at h
  simpa using h
private lemma boolDown (p:Nat → Bool) (hstep:∀ n,p (n+1)=true → p n=true)
    (k n:Nat) (hk:k≤n) (hn:p n=true):p k=true:=by
  induction hdiff:n-k generalizing n with
 |zero =>
    have:n=k:=by omega
    subst this
    exact hn
 |succ m ih =>
    have hn1:n=(n-1)+1:=by omega
    rw [hn1] at hn
    exact ih (n-1) (by omega) (hstep (n-1) hn) (by omega)
private lemma downFe (k n:Nat) (hk:k≤n) (h:loopFe n=true):loopFe k=true :=
  boolDown loopFe (fun n h=>(predFe n h).2) k n hk h
private lemma downFo (j k fe free:Nat) (hj:j≤k) (h:loopFo k fe free=true) :
    loopFo j fe free=true :=
  boolDown (fun n=>loopFo n fe free) (fun n h=>(predFo n fe free h).2) j k hj h
private lemma downAe (j k fe fo:Nat) (hj:j≤k) (h:loopAe k fe fo=true) :
    loopAe j fe fo=true :=
  boolDown (fun n=>loopAe n fe fo) (fun n h=>(predAe n fe fo h).2) j k hj h
private lemma downAo (j k ae fe fo free:Nat) (hj:j≤k) (h:loopAo k ae fe fo free=true) :
    loopAo j ae fe fo free=true :=
  boolDown (fun n=>loopAo n ae fe fo free) (fun n h=>(predAo n ae fe fo free h).2) j k hj h
private lemma downSides (j i ae ao fe fo:Nat) (hj:j ≤ i) (h:sidesFrom ae ao fe fo i=true) :
    sidesFrom ae ao fe fo j=true :=
  boolDown (fun n=>sidesFrom ae ao fe fo n) (fun n h=>(predSides n ae ao fe fo h).2) j i hj h
private lemma cover_le (ae ao fe fo side mask:Nat)
    (hae:ae<64) (hao:ao<64) (hfe:fe<64) (hfo:fo<64)
    (hside:side<2) (hmask:mask<8)
    (hA:(Nat.land ao (banA ae) == 0)=true)
    (hF:(Nat.land fo (banF fe) == 0)=true)
    (hcross:crossOk ae ao fe fo=true)
    (hAS:asOk ae ao side mask=true)
    (hFS:fsOk fe fo side mask=true)
    (hscan:loopFe 64=true) :
    covN ae fe (if side=0 then mask else 0)+covN ao fo (if side=1 then mask else 0)≤10:=by
  let fF:=Nat.xor 63 (banF fe)
  let rF:=rank 6 fF fo 0 0
  let nF:=Nat.shiftLeft 1 (popc 6 fF 0)
  have hFe1:loopFe (fe+1)=true:=downFe (fe+1) 64 (by omega) hscan
  have hbanF:banF fe<64:=banF_lt ⟨fe,hfe⟩
  have hfreeF:fF<64:=xor63_lt ⟨banF fe,hbanF⟩
  have hsubF:submask fo fF=true:=submask_ban ⟨fo,hfo⟩ ⟨banF fe,hbanF⟩ hF
  have hrF:rF<nF:=rank_lt ⟨fF,hfreeF⟩ ⟨fo,hfo⟩ hsubF
  have hFo1:loopFo (rF+1) fe fF=true:=downFo (rF+1) nF fe fF (by omega) (predFe fe hFe1).1
  have hembF:embed 6 fF rF 0=fo:=embed_rank ⟨fF,hfreeF⟩ ⟨fo,hfo⟩ hsubF
  have hAeAll:loopAe 64 fe fo=true:=by
    have h:=(predFo rF fe fF hFo1).1
    rwa [hembF] at h
  let fA:=Nat.xor 63 (banA ae)
  let rA:=rank 6 fA ao 0 0
  let nA:=Nat.shiftLeft 1 (popc 6 fA 0)
  have hAe1:loopAe (ae+1) fe fo=true:=downAe (ae+1) 64 fe fo (by omega) hAeAll
  have hbanA:banA ae<64:=banA_lt ⟨ae,hae⟩
  have hfreeA:fA<64:=xor63_lt ⟨banA ae,hbanA⟩
  have hsubA:submask ao fA=true:=submask_ban ⟨ao,hao⟩ ⟨banA ae,hbanA⟩ hA
  have hrA:rA<nA:=rank_lt ⟨fA,hfreeA⟩ ⟨ao,hao⟩ hsubA
  have hAo1:loopAo (rA+1) ae fe fo fA=true :=
    downAo (rA+1) nA ae fe fo fA (by omega) (predAe ae fe fo hAe1).1
  have hembA:embed 6 fA rA 0=ao:=embed_rank ⟨fA,hfreeA⟩ ⟨ao,hao⟩ hsubA
  have hSides:sides ae ao fe fo=true:=by
    have h:=(predAo rA ae fe fo fA hAo1).1
    rwa [hembA] at h
  let idx:=side*8+mask
  have hAt:=(predSides idx ae ao fe fo
    (downSides (idx+1) 16 ae ao fe fo (by omega) (by simpa [sides] using hSides))).1
  have hdiv:idx/8=side∧idx%8=mask:=by omega
  have hOne:one ae ao fe fo side mask=true:=by simpa [sideAt,hdiv.1,hdiv.2] using hAt
  unfold one at hOne
  simp [hcross,hAS,hFS] at hOne
  simpa using hOne
private def pack (b0 b1 b2 b3 b4 b5:Bool):Nat :=
  (if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0) +
    (if b3 then 8 else 0)+(if b4 then 16 else 0)+(if b5 then 32 else 0)
private lemma pack_lt (b0 b1 b2 b3 b4 b5:Bool):pack b0 b1 b2 b3 b4 b5<64:=by
  revert b0 b1 b2 b3 b4 b5; decide
private lemma bit_pack (b0 b1 b2 b3 b4 b5:Bool) (t:Fin 6) :
    bit (pack b0 b1 b2 b3 b4 b5) t.val =
      (if t.val=0 then b0 else if t.val=1 then b1 else if t.val=2 then b2
        else if t.val=3 then b3 else if t.val=4 then b4 else b5):=by
  revert b0 b1 b2 b3 b4 b5 t; decide
private def covered (a f d t:Nat):Bool :=
  bit a t || bit a ((t+5)%6) || bit f t || bit f ((t+4)%6) ||
    bit d t || bit d ((t+3)%6)
private lemma cov_sum (a f d:Nat) :
    covN a f d =
      (if covered a f d 0 then 1 else 0)+(if covered a f d 1 then 1 else 0) +
      (if covered a f d 2 then 1 else 0)+(if covered a f d 3 then 1 else 0) +
      (if covered a f d 4 then 1 else 0)+(if covered a f d 5 then 1 else 0):=by
  unfold covN covered
  rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma fsFrom (fe fo:Fin 64) (side:Fin 2) (mask:Fin 8)
    (h:∀ t u:Fin 6,bit fe.val t.val=true → bit mask.val u.val=true →
      fsBad (2*t.val) (sLab side.val u.val)=false)
    (h2:∀ t u:Fin 6,bit fo.val t.val=true → bit mask.val u.val=true →
      fsBad (2*t.val+1) (sLab side.val u.val)=false) :
    fsOk fe.val fo.val side.val mask.val=true:=by
  revert fe fo side mask h h2; decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma asFrom (ae ao:Fin 64) (side:Fin 2) (mask:Fin 8)
    (h:∀ t u:Fin 6,bit ae.val t.val=true → bit mask.val u.val=true →
      asBad (2*t.val) (sLab side.val u.val)=false)
    (h2:∀ t u:Fin 6,bit ao.val t.val=true → bit mask.val u.val=true →
      asBad (2*t.val+1) (sLab side.val u.val)=false) :
    asOk ae.val ao.val side.val mask.val=true:=by
  revert ae ao side mask h h2; decide
private lemma aLand (e o:Fin 64)
    (h:∀ t:Fin 6,bit e.val t.val=true →
      bit o.val t.val=false∧bit o.val ((t.val+5)%6)=false) :
    (Nat.land o.val (banA e.val) == 0)=true:=by
  revert e o h; decide
private lemma fLand (e o:Fin 64)
    (h:∀ t:Fin 6,bit e.val t.val=true →
      bit o.val t.val=false∧bit o.val ((t.val+1)%6)=false ∧
      bit o.val ((t.val+4)%6)=false∧bit o.val ((t.val+5)%6)=false) :
    (Nat.land o.val (banF e.val) == 0)=true:=by
  revert e o h; decide
private lemma sum_miss (b0 b1 b2 b3 b4 b5:Bool)
    (h:(if b0 then 1 else 0)+(if b1 then 1 else 0)+(if b2 then 1 else 0) +
      (if b3 then 1 else 0)+(if b4 then 1 else 0)+(if b5 then 1 else 0)<6) :
    b0=false∨b1=false∨b2=false∨b3=false∨b4=false∨b5=false:=by
  revert b0 b1 b2 b3 b4 b5 h; decide
@[simp] private lemma addF12 (i n m:Fin 12):(i+n)+m=i+(n+m):=by revert i n m; decide
private lemma addCancel12 (i x y:Fin 12) (h:i+x=i+y):x=y:=by
  revert i x y h; decide
private lemma subAdd12 (a b:Fin 12):a+(b-a)=b:=by revert a b; decide
private lemma fin6_eq (t:Fin 6) :
    t.val=0∨t.val=1∨t.val=2∨t.val=3∨t.val=4∨t.val=5:=by
  revert t; decide
private lemma fin12_nz (d:Fin 12) (h:d≠0) :
    d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9 ∨
      d=10∨d=11:=by
  revert d h; decide
private lemma diffAdd (x y d:Fin 12) (h:diff12 x.val y.val=d.val):x=y+d:=by
  revert x y d h; decide
private lemma fsOr (f s:Fin 12) (h:fsBad f.val s.val=true) :
    diff12 f.val s.val=0∨diff12 f.val s.val=1∨diff12 f.val s.val=2 ∨
      diff12 f.val s.val=4∨diff12 f.val s.val=6∨diff12 f.val s.val=7 ∨
      diff12 f.val s.val=8∨diff12 f.val s.val=10:=by
  revert f s h; decide
private lemma asOr (a s:Fin 12) (h:asBad a.val s.val=true) :
    diff12 s.val a.val=1∨diff12 s.val a.val=7:=by
  revert a s h; decide
private def afBad (a f:Nat):Bool :=
  diff12 f a == 3 || diff12 f a == 4 || diff12 f a == 11
private lemma afOr (a f:Fin 12) (h:afBad a.val f.val=true) :
    diff12 f.val a.val=3∨diff12 f.val a.val=4∨diff12 f.val a.val=11:=by
  revert a f h; decide
private lemma oddDist (te to_:Fin 6) :
    diff12 (2*to_.val+1) (2*te.val)=1∨diff12 (2*to_.val+1) (2*te.val)=3 ∨
      diff12 (2*to_.val+1) (2*te.val)=5∨diff12 (2*to_.val+1) (2*te.val)=7 ∨
      diff12 (2*to_.val+1) (2*te.val)=9 ∨
      diff12 (2*to_.val+1) (2*te.val)=11:=by
  revert te to_; decide
private lemma orsF (a b c d e f:Bool) (h:(a || b || c || d || e || f)=false) :
    a=false∧b=false∧c=false∧d=false∧e=false∧f=false:=by
  revert a b c d e f h; decide
private lemma bitMemE (P:Fin 12 → Prop) [DecidablePred P] (t:Fin 6)
    (h:bit (pack (decide (P 0)) (decide (P 2)) (decide (P 4)) (decide (P 6)) (decide (P 8))
      (decide (P 10))) t.val=true) :
    P ⟨2*t.val,by have:=t.isLt; omega⟩:=by
  rcases fin6_eq t with h6|h6|h6|h6|h6|h6
  all_goals
    have hb:=bit_pack (decide (P 0)) (decide (P 2)) (decide (P 4)) (decide (P 6))
      (decide (P 8)) (decide (P 10)) t
    simp [h6] at hb h
    rw [hb] at h
    simpa [h6] using of_decide_eq_true h
private lemma bitMemO (P:Fin 12 → Prop) [DecidablePred P] (t:Fin 6)
    (h:bit (pack (decide (P 1)) (decide (P 3)) (decide (P 5)) (decide (P 7)) (decide (P 9))
      (decide (P 11))) t.val=true) :
    P ⟨2*t.val+1,by have:=t.isLt; omega⟩:=by
  rcases fin6_eq t with h6|h6|h6|h6|h6|h6
  all_goals
    have hb:=bit_pack (decide (P 1)) (decide (P 3)) (decide (P 5)) (decide (P 7))
      (decide (P 9)) (decide (P 11)) t
    simp [h6] at hb h
    rw [hb] at h
    simpa [h6] using of_decide_eq_true h
private lemma memBitE (P:Fin 12 → Prop) [DecidablePred P] (t:Fin 6)
    (h:P ⟨2*t.val,by have:=t.isLt; omega⟩) :
    bit (pack (decide (P 0)) (decide (P 2)) (decide (P 4)) (decide (P 6)) (decide (P 8))
      (decide (P 10))) t.val=true:=by
  rcases fin6_eq t with h6|h6|h6|h6|h6|h6
  all_goals
    simp [h6] at h ⊢
    have hb:=bit_pack (decide (P 0)) (decide (P 2)) (decide (P 4)) (decide (P 6))
      (decide (P 8)) (decide (P 10)) t
    simp [h6] at hb
    rw [hb]
    exact decide_eq_true h
private lemma memBitO (P:Fin 12 → Prop) [DecidablePred P] (t:Fin 6)
    (h:P ⟨2*t.val+1,by have:=t.isLt; omega⟩) :
    bit (pack (decide (P 1)) (decide (P 3)) (decide (P 5)) (decide (P 7)) (decide (P 9))
      (decide (P 11))) t.val=true:=by
  rcases fin6_eq t with h6|h6|h6|h6|h6|h6
  all_goals
    simp [h6] at h ⊢
    have hb:=bit_pack (decide (P 1)) (decide (P 3)) (decide (P 5)) (decide (P 7))
      (decide (P 9)) (decide (P 11)) t
    simp [h6] at hb
    rw [hb]
    exact decide_eq_true h
private def eLab (t:Fin 6):Fin 12:=⟨2*t.val,by have:=t.isLt; omega⟩
private def oLab (t:Fin 6):Fin 12:=⟨2*t.val+1,by have:=t.isLt; omega⟩
private lemma eSucc (t:Fin 6):eLab t+1=oLab t:=by
  apply Fin.ext
  simp [eLab,oLab,Fin.val_add]
  have:=t.isLt
  omega
private lemma ne12 (i n:Fin 12) (hn:n≠0):i≠i+n:=by revert i n hn; decide
private lemma w75 (i:Fin 12):(i+7)+5=i:=by revert i; decide
private lemma w84 (i:Fin 12):(i+8)+4=i:=by revert i; decide
private lemma w93 (i:Fin 12):(i+9)+3=i:=by revert i; decide
private lemma w102 (i:Fin 12):(i+10)+2=i:=by revert i; decide
private lemma packLow (b0 b1 b2:Bool):pack b0 b1 b2 false false false<8:=by
  cases b0 <;> cases b1 <;> cases b2 <;> decide
private lemma cov_le6 (a f d:Nat):covN a f d≤6:=by
  dsimp [covN]
  have one (b:Bool):(if b then (1:Nat) else 0)≤1:=by cases b <;> simp
  have h0:=one (bit a 0 || bit a 5 || bit f 0 || bit f 4 || bit d 0 || bit d 3)
  have h1:=one (bit a 1 || bit a 0 || bit f 1 || bit f 5 || bit d 1 || bit d 4)
  have h2:=one (bit a 2 || bit a 1 || bit f 2 || bit f 0 || bit d 2 || bit d 5)
  have h3:=one (bit a 3 || bit a 2 || bit f 3 || bit f 1 || bit d 3 || bit d 0)
  have h4:=one (bit a 4 || bit a 3 || bit f 4 || bit f 2 || bit d 4 || bit d 1)
  have h5:=one (bit a 5 || bit a 4 || bit f 5 || bit f 3 || bit d 5 || bit d 2)
  omega
private lemma afTab (t:Fin 6) :
    afBad (2*t.val) (2*((t.val+2)%6))=true ∧
    afBad (2*t.val+1) (2*((t.val+2)%6)+1)=true ∧
    afBad (2*t.val) (2*((t.val+1)%6)+1)=true ∧
    afBad (2*t.val) (2*((t.val+5)%6)+1)=true ∧
    afBad (2*t.val+1) (2*t.val)=true ∧
    afBad (2*t.val+1) (2*((t.val+2)%6))=true:=by
  revert t; decide
private lemma low3 (b0 b1 b2:Bool) (u:Fin 6)
    (h:bit (pack b0 b1 b2 false false false) u.val=true) :
    (u.val=0∧b0=true)∨(u.val=1∧b1=true)∨(u.val=2∧b2=true):=by
  revert b0 b1 b2 u h; decide
private lemma crossOne (ae ao fe fo:Nat) (t:Fin 6)
    (h1:bit ae t.val=true → bit fo ((t.val+1)%6)=false∧bit fo ((t.val+5)%6)=false)
    (h2:bit ao t.val=true → bit fe t.val=false∧bit fe ((t.val+2)%6)=false)
    (h3:bit ae t.val=true → bit fe ((t.val+2)%6)=false)
    (h4:bit ao t.val=true → bit fo ((t.val+2)%6)=false) :
    crossAt ae ao fe fo t.val=true:=by
  unfold crossAt
  cases b1:bit ae t.val <;> cases b2:bit fo ((t.val+1)%6) <;>
    cases b3:bit fo ((t.val+5)%6) <;> cases b4:bit ao t.val <;>
    cases b5:bit fe t.val <;> cases b6:bit fe ((t.val+2)%6) <;>
    cases b7:bit fo ((t.val+2)%6) <;> simp_all
private lemma crossAll (ae ao fe fo:Nat)
    (h1:∀ t:Fin 6,bit ae t.val=true →
      bit fo ((t.val+1)%6)=false∧bit fo ((t.val+5)%6)=false)
    (h2:∀ t:Fin 6,bit ao t.val=true →
      bit fe t.val=false∧bit fe ((t.val+2)%6)=false)
    (h3:∀ t:Fin 6,bit ae t.val=true → bit fe ((t.val+2)%6)=false)
    (h4:∀ t:Fin 6,bit ao t.val=true → bit fo ((t.val+2)%6)=false) :
    crossOk ae ao fe fo=true:=by
  unfold crossOk
  have z0:crossAt ae ao fe fo 0=true:=by simpa using crossOne ae ao fe fo 0 (h1 0) (h2 0) (h3 0) (h4 0)
  have z1:crossAt ae ao fe fo 1=true:=by simpa using crossOne ae ao fe fo 1 (h1 1) (h2 1) (h3 1) (h4 1)
  have z2:crossAt ae ao fe fo 2=true:=by simpa using crossOne ae ao fe fo 2 (h1 2) (h2 2) (h3 2) (h4 2)
  have z3:crossAt ae ao fe fo 3=true:=by simpa using crossOne ae ao fe fo 3 (h1 3) (h2 3) (h3 3) (h4 3)
  have z4:crossAt ae ao fe fo 4=true:=by simpa using crossOne ae ao fe fo 4 (h1 4) (h2 4) (h3 4) (h4 4)
  have z5:crossAt ae ao fe fo 5=true:=by simpa using crossOne ae ao fe fo 5 (h1 5) (h2 5) (h3 5) (h4 5)
  simp [z0,z1,z2,z3,z4,z5]
private lemma ham12 {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin:3<=G.minDegree) (hcard:Fintype.card V=12)
    {w:V} {c:G.Walk w w} (hc:c.IsCycle) (hlen:c.length=12)
    (hscan:loopFe 64=true) :
    ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
  classical
  let Goal:Prop:=∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k
  haveI:DecidableEq V:=Classical.typeDecidableEq V
  let p:=c.take 11
  have hp:p.IsPath:=hc.isPath_take (by omega)
  have hplen:p.length=11:=by simp [p,Walk.take_length,hlen]
  let vert (i:Fin 12):V:=p.getVert i.val
  have hclose:G.Adj (p.getVert 11) (p.getVert 0):=by
    have h12:c.getVert 12=c.getVert 0:=by
      rw [show (12:ℕ)=c.length from hlen.symm,c.getVert_length,c.getVert_zero]
    simpa [p,Walk.take_getVert,h12] using c.adj_getVert_succ (i:=11) (by omega)
  have edge1 (i:Fin 12):G.Adj (vert i) (vert (i+1)):=by
    by_cases hi:i.val=11
    · have hi':i=11:=Fin.ext (by simpa using hi)
      have h1:i+1=0:=by apply Fin.ext; rw [hi',Fin.val_add]; omega
      simpa [vert,hi',h1] using hclose
    · have hs:(i+1).val=i.val+1:=by rw [Fin.val_add]; have:=i.isLt; omega
      simpa [vert,hs] using p.adj_getVert_succ (i:=i.val) (by have:=i.isLt; simp [hplen]; omega)
  have vert_inj {i j:Fin 12} (h:vert i=vert j):i=j:=by
    apply Fin.ext
    exact hp.getVert_injOn (by simp [Set.mem_setOf_eq,hplen]; omega)
      (by simp [Set.mem_setOf_eq,hplen]; omega) (by simpa [vert] using h)
  have vne {i j:Fin 12} (h:i≠j):vert i≠vert j:=fun e=>h (vert_inj e)
  have ndMap (o:List (Fin 12)) (ho:o.Nodup):(o.map vert).Nodup :=
    List.Nodup.map_on (fun _ _ _ _ h=>vert_inj h) ho
  have C4 {v0 v1 v2 v3:V} (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3)
      (h30:G.Adj v3 v0) (h02:v0≠v2) (h13:v1≠v3) :
      Goal:=by
    obtain ⟨v,w,hw,hl⟩:=e4 h01 h12 h23 h30 h02 h13
    exact ⟨2,v,w,by decide,hw,by rw [hl]; decide⟩
  have C8 {v0 v1 v2 v3 v4 v5 v6 v7:V} (h01:G.Adj v0 v1) (h12:G.Adj v1 v2)
      (h23:G.Adj v2 v3) (h34:G.Adj v3 v4) (h45:G.Adj v4 v5) (h56:G.Adj v5 v6)
      (h67:G.Adj v6 v7) (h70:G.Adj v7 v0)
      (hn:([v0,v1,v2,v3,v4,v5,v6,v7]:List V).Nodup) :
      Goal:=by
    obtain ⟨v,w,hw,hl⟩:=e8 h01 h12 h23 h34 h45 h56 h67 h70 hn
    exact ⟨3,v,w,by decide,hw,by rw [hl]; decide⟩
  have D (i:Fin 12) (o:List (Fin 12)) (ho:o.Nodup:=by decide) :
      ((o.map (fun s=>i+s)).map vert).Nodup :=
    ndMap _ (List.Nodup.map_on (fun x _ y _ h=>addCancel12 i x y h) ho)
  have N (i n:Fin 12) (hn:n≠0:=by decide):vert i≠vert (i+n):=vne (ne12 i n hn)
  have e (a b:Fin 12) (h:a+1=b:=by simpa):G.Adj (vert a) (vert b):=by
    simpa [h] using edge1 a
  by_cases h3:∃ i:Fin 12,G.Adj (vert i) (vert (i+3))
  · obtain ⟨i,hi⟩:=h3
    exact C4 (e i (i+1)) (e (i+1) (i+2)) (e (i+2) (i+3)) hi.symm (by simpa using N i 2)
      (by simpa using N (i+1) 2)
  by_cases h5:∃ i:Fin 12,G.Adj (vert i) (vert (i+5))
  · obtain ⟨i,hi⟩:=h5
    exact C8 ((e (i+11) i).symm) ((e (i+10) (i+11)).symm) ((e (i+9) (i+10)).symm)
      ((e (i+8) (i+9)).symm) ((e (i+7) (i+8)).symm) ((e (i+6) (i+7)).symm)
      ((e (i+5) (i+6)).symm) hi.symm
      (by simpa using D i [0,11,10,9,8,7,6,5])
  let A:Finset (Fin 12):=Finset.univ.filter fun i=>G.Adj (vert i) (vert (i+2))
  let F:Finset (Fin 12):=Finset.univ.filter fun i=>G.Adj (vert i) (vert (i+4))
  let S:Finset (Fin 12):=Finset.univ.filter fun i=>G.Adj (vert i) (vert (i+6))
  have a2 (a b:Fin 12) (ha:a∈A) (h:a+2=b:=by simpa) :
      G.Adj (vert a) (vert b):=by simpa [h] using (Finset.mem_filter.mp ha).2
  have f4 (a b:Fin 12) (ha:a∈F) (h:a+4=b:=by simpa) :
      G.Adj (vert a) (vert b):=by simpa [h] using (Finset.mem_filter.mp ha).2
  have s6 (a b:Fin 12) (ha:a∈S) (h:a+6=b:=by simpa) :
      G.Adj (vert a) (vert b):=by simpa [h] using (Finset.mem_filter.mp ha).2
  by_cases hA1:∃ a:Fin 12,a∈A∧a+1∈A
  · obtain ⟨a,ha,ha1⟩:=hA1
    exact C4 ((e a (a+1)).symm) (a2 a (a+2) ha) (e (a+2) (a+3))
      ((a2 (a+1) (a+3) ha1).symm) (by simpa using N (a+1) 1) (by simpa using N a 3)
  by_cases hF1:∃ a:Fin 12,a∈F∧a+1∈F
  · obtain ⟨a,ha,hb⟩:=hF1
    exact C4 ((e a (a+1)).symm) (f4 a (a+4) ha) (e (a+4) (a+5))
      ((f4 (a+1) (a+5) hb).symm) (by simpa using N (a+1) 3) (by simpa using N a 5)
  by_cases hF3:∃ a:Fin 12,a∈F∧a+3∈F
  · obtain ⟨a,ha,hb⟩:=hF3
    exact C8 (e a (a+1)) (e (a+1) (a+2)) (e (a+2) (a+3)) (f4 (a+3) (a+7) hb)
      ((e (a+6) (a+7)).symm) ((e (a+5) (a+6)).symm) ((e (a+4) (a+5)).symm)
      ((f4 a (a+4) ha).symm) (by simpa using D a [0,1,2,3,7,6,5,4])
  by_cases hS1:∃ a:Fin 12,a∈S∧a+1∈S
  · obtain ⟨a,ha,hb⟩:=hS1
    exact C4 ((e a (a+1)).symm) (s6 a (a+6) ha) (e (a+6) (a+7))
      ((s6 (a+1) (a+7) hb).symm) (by simpa using N (a+1) 5) (by simpa using N a 7)
  by_cases hS3:∃ a:Fin 12,a∈S∧a+3∈S
  · obtain ⟨a,ha,hb⟩:=hS3
    exact C8 (e a (a+1)) (e (a+1) (a+2)) (e (a+2) (a+3)) (s6 (a+3) (a+9) hb)
      ((e (a+8) (a+9)).symm) ((e (a+7) (a+8)).symm) ((e (a+6) (a+7)).symm)
      ((s6 a (a+6) ha).symm) (by simpa using D a [0,1,2,3,9,8,7,6])
  by_cases hS5:∃ a:Fin 12,a∈S∧a+5∈S
  · obtain ⟨a,ha,hb⟩:=hS5
    exact C4 ((e (a+11) a).symm) ((s6 (a+5) (a+11) hb).symm) (e (a+5) (a+6))
      ((s6 a (a+6) ha).symm) (by simpa using N a 5) (by simpa using N (a+11) 7)
  by_cases noAF:∃ a f:Fin 12,a∈A∧f∈F∧afBad a.val f.val=true
  · obtain ⟨a,f,ha,hf,hb⟩:=noAF
    rcases afOr a f hb with h|h|h
    · have hf3:f=a+3:=diffAdd f a ⟨3,by decide⟩ h
      exact C8 (a2 a (a+2) ha) (e (a+2) (a+3)) (f4 (a+3) (a+7) (hf3▸hf))
        (e (a+7) (a+8)) (e (a+8) (a+9)) (e (a+9) (a+10)) (e (a+10) (a+11))
        (e (a+11) a) (by simpa using D a [0,2,3,7,8,9,10,11])
    · have hf4:f=a+4:=diffAdd f a ⟨4,by decide⟩ h
      exact C8 (a2 a (a+2) ha) (e (a+2) (a+3)) (e (a+3) (a+4))
        (f4 (a+4) (a+8) (hf4▸hf)) (e (a+8) (a+9)) (e (a+9) (a+10))
        (e (a+10) (a+11)) (e (a+11) a) (by simpa using D a [0,2,3,4,8,9,10,11])
    · have hf11:f=a+11:=diffAdd f a ⟨11,by decide⟩ h
      exact C4 (a2 a (a+2) ha) (e (a+2) (a+3)) ((f4 (a+11) (a+3) (hf11▸hf)).symm)
        (e (a+11) a) (by simpa using N a 3) (by simpa using N (a+2) 9)
  by_cases noAS:∃ a s:Fin 12,a∈A∧s∈S∧asBad a.val s.val=true
  · obtain ⟨a,s,ha,hs,hb⟩:=noAS
    rcases asOr a s hb with h|h
    · have hs1:s=a+1:=diffAdd s a ⟨1,by decide⟩ h
      have ha11:a=s+11:=by
        have:(a+1)+11=a:=by simp [addF12]
        simpa [hs1] using this.symm
      exact C8 (e s (s+1)) ((a2 (s+11) (s+1) (ha11▸ha)).symm)
        ((e (s+10) (s+11)).symm) ((e (s+9) (s+10)).symm) ((e (s+8) (s+9)).symm)
        ((e (s+7) (s+8)).symm) ((e (s+6) (s+7)).symm) ((s6 s (s+6) hs).symm)
        (by simpa using D s [0,1,11,10,9,8,7,6])
    · have hs7:s=a+7:=diffAdd s a ⟨7,by decide⟩ h
      have ha5:a=s+5:=by
        have:(a+7)+5=a:=by simp [addF12]
        simpa [hs7] using this.symm
      exact C8 (e s (s+1)) (e (s+1) (s+2)) (e (s+2) (s+3)) (e (s+3) (s+4))
        (e (s+4) (s+5)) (a2 (s+5) (s+7) (ha5▸ha)) ((e (s+6) (s+7)).symm)
        ((s6 s (s+6) hs).symm) (by simpa using D s [0,1,2,3,4,5,7,6])
  by_cases noFS:∃ f s:Fin 12,f∈F∧s∈S∧fsBad f.val s.val=true
  · obtain ⟨f,s,hf,hs,hb⟩:=noFS
    rcases fsOr f s hb with h|h|h|h|h|h|h|h
    · have hf0:f=s:=by simpa using diffAdd f s ⟨0,by decide⟩ h
      exact C4 (s6 s (s+6) hs) ((e (s+5) (s+6)).symm) ((e (s+4) (s+5)).symm)
        ((f4 s (s+4) (hf0▸hf)).symm) (by simpa using N s 5)
        (by simpa using (N (s+4) 2).symm)
    · have hf1:f=s+1:=diffAdd f s ⟨1,by decide⟩ h
      exact C4 (e s (s+1)) (f4 (s+1) (s+5) (hf1▸hf)) (e (s+5) (s+6))
        ((s6 s (s+6) hs).symm) (by simpa using N s 5) (by simpa using N (s+1) 5)
    · have hf2:f=s+2:=diffAdd f s ⟨2,by decide⟩ h
      exact C4 (e s (s+1)) (e (s+1) (s+2)) (f4 (s+2) (s+6) (hf2▸hf))
        ((s6 s (s+6) hs).symm) (by simpa using N s 2) (by simpa using N (s+1) 5)
    · have hf4:f=s+4:=diffAdd f s ⟨4,by decide⟩ h
      exact C8 (e s (s+1)) (e (s+1) (s+2)) (e (s+2) (s+3)) (e (s+3) (s+4))
        (f4 (s+4) (s+8) (hf4▸hf)) ((e (s+7) (s+8)).symm) ((e (s+6) (s+7)).symm)
        ((s6 s (s+6) hs).symm) (by simpa using D s [0,1,2,3,4,8,7,6])
    · have hf6:f=s+6:=diffAdd f s ⟨6,by decide⟩ h
      exact C4 ((e (s+11) s).symm) ((e (s+10) (s+11)).symm)
        ((f4 (s+6) (s+10) (hf6▸hf)).symm) ((s6 s (s+6) hs).symm)
        (by simpa using N s 10) (by simpa using N (s+11) 7)
    · have hf7:f=s+7:=diffAdd f s ⟨7,by decide⟩ h
      exact C4 ((e (s+11) s).symm) ((f4 (s+7) (s+11) (hf7▸hf)).symm)
        ((e (s+6) (s+7)).symm) ((s6 s (s+6) hs).symm)
        (by simpa using N s 7) (by simpa using N (s+11) 7)
    · have hf8:f=s+8:=diffAdd f s ⟨8,by decide⟩ h
      exact C4 (s6 s (s+6) hs) (e (s+6) (s+7)) (e (s+7) (s+8))
        (f4 (s+8) s (hf8▸hf)) (by simpa using N s 7) (by simpa using N (s+6) 2)
    · have hf10:f=s+10:=diffAdd f s ⟨10,by decide⟩ h
      exact C8 (e s (s+1)) (e (s+1) (s+2)) ((f4 (s+10) (s+2) (hf10▸hf)).symm)
        ((e (s+9) (s+10)).symm) ((e (s+8) (s+9)).symm) ((e (s+7) (s+8)).symm)
        ((e (s+6) (s+7)).symm) ((s6 s (s+6) hs).symm)
        (by simpa using D s [0,1,2,10,9,8,7,6])
  have h66 (a:Fin 12):(a+6)+6=a:=by simp [addF12]
  have sflip (a:Fin 12) (ha:a∈S):a+6∈S:=by
    have h:=(Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [h66 a] using h.symm⟩
  have sflipI (a:Fin 12):a∈S ↔ a+6∈S :=
    ⟨sflip a,fun h=>by simpa [h66 a] using sflip (a+6) h⟩
  have noMix:(¬ ∃ t:Fin 6,eLab t∈S)∨(¬ ∃ t:Fin 6,oLab t∈S):=by
    by_cases hE:∃ t:Fin 6,eLab t∈S
    · by_cases hO:∃ t:Fin 6,oLab t∈S
      · obtain ⟨te,he⟩:=hE
        obtain ⟨tz,hz⟩:=hO
        rcases oddDist te tz with h|h|h|h|h|h
        · exact False.elim (hS1 ⟨eLab te,he,(diffAdd (oLab tz) (eLab te) ⟨1,by decide⟩ h)▸hz⟩)
        · exact False.elim (hS3 ⟨eLab te,he,(diffAdd (oLab tz) (eLab te) ⟨3,by decide⟩ h)▸hz⟩)
        · exact False.elim (hS5 ⟨eLab te,he,(diffAdd (oLab tz) (eLab te) ⟨5,by decide⟩ h)▸hz⟩)
        · have ho6:=sflip (oLab tz) hz
          have hshift:oLab tz+6=eLab te+1:=by
            have heq:=diffAdd (oLab tz) (eLab te) ⟨7,by decide⟩ h
            simpa [heq]
          exact False.elim (hS1 ⟨eLab te,he,by simpa [hshift] using ho6⟩)
        · have ho6:=sflip (oLab tz) hz
          have hshift:oLab tz+6=eLab te+3:=by
            have heq:=diffAdd (oLab tz) (eLab te) ⟨9,by decide⟩ h
            simpa [heq]
          exact False.elim (hS3 ⟨eLab te,he,by simpa [hshift] using ho6⟩)
        · have hback:oLab tz+1=eLab te:=by
            have heq:=diffAdd (oLab tz) (eLab te) ⟨11,by decide⟩ h
            simpa [heq]
          exact False.elim (hS1 ⟨oLab tz,hz,by simpa [hback] using he⟩)
      · exact Or.inr hO
    · exact Or.inl hE
  let ae:=pack (decide ((0:Fin 12)∈A)) (decide ((2:Fin 12)∈A)) (decide ((4:Fin 12)∈A))
    (decide ((6:Fin 12)∈A)) (decide ((8:Fin 12)∈A)) (decide ((10:Fin 12)∈A))
  let ao:=pack (decide ((1:Fin 12)∈A)) (decide ((3:Fin 12)∈A)) (decide ((5:Fin 12)∈A))
    (decide ((7:Fin 12)∈A)) (decide ((9:Fin 12)∈A)) (decide ((11:Fin 12)∈A))
  let fe:=pack (decide ((0:Fin 12)∈F)) (decide ((2:Fin 12)∈F)) (decide ((4:Fin 12)∈F))
    (decide ((6:Fin 12)∈F)) (decide ((8:Fin 12)∈F)) (decide ((10:Fin 12)∈F))
  let fo:=pack (decide ((1:Fin 12)∈F)) (decide ((3:Fin 12)∈F)) (decide ((5:Fin 12)∈F))
    (decide ((7:Fin 12)∈F)) (decide ((9:Fin 12)∈F)) (decide ((11:Fin 12)∈F))
  have eEq (t:Fin 6):eLab t=⟨2*t.val,by have:=t.isLt; omega⟩:=by apply Fin.ext; simp [eLab]
  have oEq (t:Fin 6):oLab t=⟨2*t.val+1,by have:=t.isLt; omega⟩:=by
    apply Fin.ext; simp [oLab]
  have inAE (t:Fin 6) (ht:bit ae t.val=true):eLab t∈A:=by
    simpa [← eEq t] using bitMemE (fun i=>i∈A) t ht
  have inAO (t:Fin 6) (ht:bit ao t.val=true):oLab t∈A:=by
    simpa [← oEq t] using bitMemO (fun i=>i∈A) t ht
  have inFE (t:Fin 6) (ht:bit fe t.val=true):eLab t∈F:=by
    simpa [← eEq t] using bitMemE (fun i=>i∈F) t ht
  have inFO (t:Fin 6) (ht:bit fo t.val=true):oLab t∈F:=by
    simpa [← oEq t] using bitMemO (fun i=>i∈F) t ht
  have notAE (t:Fin 6) (hb:bit ae t.val=false):eLab t∉A:=by
    intro hs
    exact Bool.false_ne_true (hb.symm.trans (memBitE (fun i=>i∈A) t (by simpa [eEq t] using hs)))
  have notAO (t:Fin 6) (hb:bit ao t.val=false):oLab t∉A:=by
    intro hs
    exact Bool.false_ne_true (hb.symm.trans (memBitO (fun i=>i∈A) t (by simpa [oEq t] using hs)))
  have notFE (t:Fin 6) (hb:bit fe t.val=false):eLab t∉F:=by
    intro hs
    exact Bool.false_ne_true (hb.symm.trans (memBitE (fun i=>i∈F) t (by simpa [eEq t] using hs)))
  have notFO (t:Fin 6) (hb:bit fo t.val=false):oLab t∉F:=by
    intro hs
    exact Bool.false_ne_true (hb.symm.trans (memBitO (fun i=>i∈F) t (by simpa [oEq t] using hs)))
  have e10 (t:Fin 6):eLab ⟨(t.val+5)%6,by have:=t.isLt; omega⟩=eLab t+10:=by
    apply Fin.ext; simp [eLab,Fin.val_add]; omega
  have e8s (t:Fin 6):eLab ⟨(t.val+4)%6,by have:=t.isLt; omega⟩=eLab t+8:=by
    apply Fin.ext; simp [eLab,Fin.val_add]; omega
  have e6s (t:Fin 6):eLab ⟨(t.val+3)%6,by have:=t.isLt; omega⟩=eLab t+6:=by
    apply Fin.ext; simp [eLab,Fin.val_add]; omega
  have o10 (t:Fin 6):oLab ⟨(t.val+5)%6,by have:=t.isLt; omega⟩=oLab t+10:=by
    apply Fin.ext; simp [oLab,Fin.val_add]; omega
  have o8s (t:Fin 6):oLab ⟨(t.val+4)%6,by have:=t.isLt; omega⟩=oLab t+8:=by
    apply Fin.ext; simp [oLab,Fin.val_add]; omega
  have o6s (t:Fin 6):oLab ⟨(t.val+3)%6,by have:=t.isLt; omega⟩=oLab t+6:=by
    apply Fin.ext; simp [oLab,Fin.val_add]; omega
  have hAL:(Nat.land ao (banA ae) == 0)=true :=
    aLand ⟨ae,pack_lt _ _ _ _ _ _⟩ ⟨ao,pack_lt _ _ _ _ _ _⟩ (by
      intro t ht
      refine ⟨?_,?_⟩
      · cases hb:bit ao t.val with
       |false=>rfl
       |true=>exact False.elim (hA1 ⟨eLab t,inAE t ht,by simpa [eSucc t] using inAO t hb⟩)
      · cases hb:bit ao ((t.val+5)%6) with
       |false=>rfl
       |true =>
          let u:Fin 6:=⟨(t.val+5)%6,by have:=t.isLt; omega⟩
          have hu:oLab u+1=eLab t:=by
            apply Fin.ext
            rcases fin6_eq t with r|r|r|r|r|r <;> simp [eLab,oLab,u,r]
          exact False.elim (hA1 ⟨oLab u,inAO u hb,by simpa [hu] using inAE t ht⟩))
  have hFL:(Nat.land fo (banF fe) == 0)=true :=
    fLand ⟨fe,pack_lt _ _ _ _ _ _⟩ ⟨fo,pack_lt _ _ _ _ _ _⟩ (by
      intro t ht
      refine ⟨?_,?_,?_,?_⟩
      · cases hb:bit fo t.val with
       |false=>rfl
       |true=>exact False.elim (hF1 ⟨eLab t,inFE t ht,by simpa [eSucc t] using inFO t hb⟩)
      · cases hb:bit fo ((t.val+1)%6) with
       |false=>rfl
       |true =>
          let u:Fin 6:=⟨(t.val+1)%6,by have:=t.isLt; omega⟩
          have hu:oLab u=eLab t+3:=by
            apply Fin.ext
            rcases fin6_eq t with r|r|r|r|r|r <;> simp [eLab,oLab,u,r]
          exact False.elim (hF3 ⟨eLab t,inFE t ht,by simpa [hu] using inFO u hb⟩)
      · cases hb:bit fo ((t.val+4)%6) with
       |false=>rfl
       |true =>
          let u:Fin 6:=⟨(t.val+4)%6,by have:=t.isLt; omega⟩
          have hu:oLab u+3=eLab t:=by
            apply Fin.ext
            rcases fin6_eq t with r|r|r|r|r|r <;> simp [eLab,oLab,u,r]
          exact False.elim (hF3 ⟨oLab u,inFO u hb,by simpa [hu] using inFE t ht⟩)
      · cases hb:bit fo ((t.val+5)%6) with
       |false=>rfl
       |true =>
          let u:Fin 6:=⟨(t.val+5)%6,by have:=t.isLt; omega⟩
          have hu:oLab u+1=eLab t:=by
            apply Fin.ext
            rcases fin6_eq t with r|r|r|r|r|r <;> simp [eLab,oLab,u,r]
          exact False.elim (hF1 ⟨oLab u,inFO u hb,by simpa [hu] using inFE t ht⟩))
  have hcross:crossOk ae ao fe fo=true :=
    crossAll ae ao fe fo
      (by
        intro t ht
        refine ⟨?_,?_⟩
        · cases hb:bit fo ((t.val+1)%6) with
         |false=>rfl
         |true =>
            let u:Fin 6:=⟨(t.val+1)%6,by have:=t.isLt; omega⟩
            exact False.elim <| noAF ⟨eLab t,oLab u,inAE t ht,inFO u hb,by simpa [eLab,oLab] using (afTab t).2.2.1⟩
        · cases hb:bit fo ((t.val+5)%6) with
         |false=>rfl
         |true =>
            let u:Fin 6:=⟨(t.val+5)%6,by have:=t.isLt; omega⟩
            exact False.elim <| noAF ⟨eLab t,oLab u,inAE t ht,inFO u hb,by simpa [eLab,oLab] using (afTab t).2.2.2.1⟩)
      (by
        intro t ht
        refine ⟨?_,?_⟩
        · cases hb:bit fe t.val with
         |false=>rfl
         |true=>exact False.elim <| noAF ⟨oLab t,eLab t,inAO t ht,inFE t hb,by simpa [eLab,oLab] using (afTab t).2.2.2.2.1⟩
        · cases hb:bit fe ((t.val+2)%6) with
         |false=>rfl
         |true =>
            let u:Fin 6:=⟨(t.val+2)%6,by have:=t.isLt; omega⟩
            exact False.elim <| noAF ⟨oLab t,eLab u,inAO t ht,inFE u hb,by simpa [eLab,oLab] using (afTab t).2.2.2.2.2⟩)
      (by
        intro t ht
        cases hb:bit fe ((t.val+2)%6) with
       |false=>rfl
       |true =>
          let u:Fin 6:=⟨(t.val+2)%6,by have:=t.isLt; omega⟩
          exact False.elim <| noAF ⟨eLab t,eLab u,inAE t ht,inFE u hb,by simpa [eLab] using (afTab t).1⟩)
      (by
        intro t ht
        cases hb:bit fo ((t.val+2)%6) with
       |false=>rfl
       |true =>
          let u:Fin 6:=⟨(t.val+2)%6,by have:=t.isLt; omega⟩
          exact False.elim <| noAF ⟨oLab t,oLab u,inAO t ht,inFO u hb,by simpa [oLab] using (afTab t).2.1⟩)
  have idx (x:V):∃ i:Fin 12,vert i=x:=by
    have huniv:c.support.dropLast.toFinset=Finset.univ:=by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hc.nodup_dropLast_support,List.length_dropLast,c.length_support]
      omega
    have hx:x∈c.support.dropLast:=by rw [← List.mem_toFinset,huniv]; exact Finset.mem_univ x
    obtain ⟨n,hn,hx⟩:=List.mem_iff_getElem.mp hx
    have hn12:n<12:=by rw [List.length_dropLast,c.length_support] at hn; omega
    refine ⟨⟨n,hn12⟩,?_⟩
    simp only [vert]
    rw [Walk.take_getVert,show min 11 n=n by omega,c.getVert_eq_support_getElem (by omega:n<=c.length),
      ← List.getElem_dropLast hn,hx]
  have dead (j:Fin 12) (nA:j∉A) (nA10:j+10∉A) (nF:j∉F) (nF8:j+8∉F)
      (nS:j∉S):False:=by
    have hdegj:3<=G.degree (vert j):=hmin.trans (G.minDegree_le_degree (vert j))
    have hsub:nbh G (vert j)⊆({vert (j+1),vert (j+11)}:Finset V):=by
      intro x hx
      have hadj:G.Adj (vert j) x:=(mNb G (vert j) x).mp hx
      obtain ⟨k,hk⟩:=idx x
      have ha:G.Adj (vert j) (vert k):=hk.symm▸hadj
      have hk':k=j+(k-j):=(subAdd12 j k).symm
      have hd0:k-j≠0:=fun h=>ha.ne (congrArg vert (show j=k by rw [hk',h,Fin.add_zero]))
      rcases fin12_nz (k-j) hd0 with hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd
      · exact Finset.mem_insert.mpr (Or.inl (hk.symm.trans (congrArg vert (show k=j+1 by rw [hk',hd]))))
      · rw [hk',hd] at ha
        exact False.elim (nA (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
      · rw [hk',hd] at ha
        exact False.elim (h3 ⟨j,ha⟩)
      · rw [hk',hd] at ha
        exact False.elim (nF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
      · rw [hk',hd] at ha
        exact False.elim (h5 ⟨j,ha⟩)
      · rw [hk',hd] at ha
        exact False.elim (nS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
      · rw [hk',hd] at ha
        exact False.elim (h5 ⟨j+7,by simpa only [w75 j] using ha.symm⟩)
      · rw [hk',hd] at ha
        exact False.elim (nF8 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [w84 j] using ha.symm⟩))
      · rw [hk',hd] at ha
        exact False.elim (h3 ⟨j+9,by simpa only [w93 j] using ha.symm⟩)
      · rw [hk',hd] at ha
        exact False.elim (nA10 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [w102 j] using ha.symm⟩))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (hk.symm.trans (congrArg vert (show k=j+11 by rw [hk',hd])))))
    exact (fewN hdegj hsub).elim
  have burst (de do_:Nat)
      (hside:Nat) (hmask:Nat) (hsideb:hside<2) (hmaskb:hmask<8)
      (hdeI:(if hside=0 then hmask else 0)=de)
      (hdoI:(if hside=1 then hmask else 0)=do_)
      (hAS:asOk ae ao hside hmask=true) (hFS:fsOk fe fo hside hmask=true)
      (killE:∀ t:Fin 6,covered ae fe de t.val=false → False)
      (killO:∀ t:Fin 6,covered ao fo do_ t.val=false → False):False:=by
    have hsum:=cover_le ae ao fe fo hside hmask (pack_lt _ _ _ _ _ _) (pack_lt _ _ _ _ _ _)
      (pack_lt _ _ _ _ _ _) (pack_lt _ _ _ _ _ _) hsideb hmaskb hAL hFL hcross hAS hFS hscan
    have hce:covN ae fe (if hside=0 then hmask else 0)≤6 :=
      cov_le6 ae fe (if hside=0 then hmask else 0)
    have hco:covN ao fo (if hside=1 then hmask else 0)≤6 :=
      cov_le6 ao fo (if hside=1 then hmask else 0)
    have hlt:covN ae fe (if hside=0 then hmask else 0)<6 ∨
        covN ao fo (if hside=1 then hmask else 0)<6:=by omega
    rcases hlt with hlt|hlt
    · have hm:=sum_miss (covered ae fe (if hside=0 then hmask else 0) 0)
        (covered ae fe (if hside=0 then hmask else 0) 1)
        (covered ae fe (if hside=0 then hmask else 0) 2)
        (covered ae fe (if hside=0 then hmask else 0) 3)
        (covered ae fe (if hside=0 then hmask else 0) 4)
        (covered ae fe (if hside=0 then hmask else 0) 5)
        (by simpa [cov_sum] using hlt)
      rcases hm with hm|hm|hm|hm|hm|hm
      · exact killE ⟨0,by decide⟩ (by simpa [hdeI] using hm)
      · exact killE ⟨1,by decide⟩ (by simpa [hdeI] using hm)
      · exact killE ⟨2,by decide⟩ (by simpa [hdeI] using hm)
      · exact killE ⟨3,by decide⟩ (by simpa [hdeI] using hm)
      · exact killE ⟨4,by decide⟩ (by simpa [hdeI] using hm)
      · exact killE ⟨5,by decide⟩ (by simpa [hdeI] using hm)
    · have hm:=sum_miss (covered ao fo (if hside=1 then hmask else 0) 0)
        (covered ao fo (if hside=1 then hmask else 0) 1)
        (covered ao fo (if hside=1 then hmask else 0) 2)
        (covered ao fo (if hside=1 then hmask else 0) 3)
        (covered ao fo (if hside=1 then hmask else 0) 4)
        (covered ao fo (if hside=1 then hmask else 0) 5)
        (by simpa [cov_sum] using hlt)
      rcases hm with hm|hm|hm|hm|hm|hm
      · exact killO ⟨0,by decide⟩ (by simpa [hdoI] using hm)
      · exact killO ⟨1,by decide⟩ (by simpa [hdoI] using hm)
      · exact killO ⟨2,by decide⟩ (by simpa [hdoI] using hm)
      · exact killO ⟨3,by decide⟩ (by simpa [hdoI] using hm)
      · exact killO ⟨4,by decide⟩ (by simpa [hdoI] using hm)
      · exact killO ⟨5,by decide⟩ (by simpa [hdoI] using hm)
  have asGate (x y:Fin 12) (hx:x∈A) (hy:y∈S):asBad x.val y.val=false:=by
    cases hbb:asBad x.val y.val with
   |false=>rfl
   |true=>exact False.elim (noAS ⟨x,y,hx,hy,hbb⟩)
  have fsGate (x y:Fin 12) (hx:x∈F) (hy:y∈S):fsBad x.val y.val=false:=by
    cases hbb:fsBad x.val y.val with
   |false=>rfl
   |true=>exact False.elim (noFS ⟨x,y,hx,hy,hbb⟩)
  have sEq0 (u:Fin 6):sLab 0 u.val=(eLab u).val:=by simp [sLab,eLab]
  have sEq1 (u:Fin 6):sLab 1 u.val=(oLab u).val:=by simp [sLab,oLab]
  have lab6e (t:Fin 6) :
      eLab ⟨(t.val+3)%6,by have:=t.isLt; omega⟩=eLab t+6:=by
    apply Fin.ext; simp [eLab,Fin.val_add]; omega
  have lab6o (t:Fin 6) :
      oLab ⟨(t.val+3)%6,by have:=t.isLt; omega⟩=oLab t+6:=by
    apply Fin.ext; simp [oLab,Fin.val_add]; omega
  have inLow (lab:Fin 6 → Fin 12) (b0 b1 b2:Bool)
      (h0:b0=decide (lab 0∈S)) (h1:b1=decide (lab 1∈S))
      (h2:b2=decide (lab 2∈S)) (u:Fin 6)
      (hu:bit (pack b0 b1 b2 false false false) u.val=true):lab u∈S:=by
    rcases low3 b0 b1 b2 u hu with ⟨hv,hb⟩|⟨hv,hb⟩|⟨hv,hb⟩
    · have hu0:u=0:=Fin.ext (by simpa using hv)
      exact (by simpa [hu0] using (of_decide_eq_true (by simpa [h0] using hb):lab 0∈S))
    · have hu1:u=1:=Fin.ext (by simpa using hv)
      exact (by simpa [hu1] using (of_decide_eq_true (by simpa [h1] using hb):lab 1∈S))
    · have hu2:u=2:=Fin.ext (by simpa using hv)
      exact (by simpa [hu2] using (of_decide_eq_true (by simpa [h2] using hb):lab 2∈S))
  have outLow (lab:Fin 6 → Fin 12) (b0 b1 b2:Bool)
      (h0:b0=decide (lab 0∈S)) (h1:b1=decide (lab 1∈S))
      (h2:b2=decide (lab 2∈S)) (u:Fin 6)
      (hu:u.val=0∨u.val=1∨u.val=2)
      (hb:bit (pack b0 b1 b2 false false false) u.val=false):lab u∉S:=by
    intro hs
    rcases hu with hu|hu|hu
    · have hu0:u=0:=Fin.ext (by simpa using hu)
      have hdec:=decide_eq_true (by simpa [hu0] using hs:lab 0∈S)
      have hb0:bit (pack b0 b1 b2 false false false) 0=b0:=by
        simpa using bit_pack b0 b1 b2 false false false ⟨0,by decide⟩
      exact Bool.false_ne_true ((hb0.symm.trans (by simpa [hu] using hb)).symm.trans (by simpa [h0] using hdec))
    · have hu1:u=1:=Fin.ext (by simpa using hu)
      have hdec:=decide_eq_true (by simpa [hu1] using hs:lab 1∈S)
      have hb1:bit (pack b0 b1 b2 false false false) 1=b1:=by
        simpa using bit_pack b0 b1 b2 false false false ⟨1,by decide⟩
      exact Bool.false_ne_true ((hb1.symm.trans (by simpa [hu] using hb)).symm.trans (by simpa [h1] using hdec))
    · have hu2:u=2:=Fin.ext (by simpa using hu)
      have hdec:=decide_eq_true (by simpa [hu2] using hs:lab 2∈S)
      have hb2:bit (pack b0 b1 b2 false false false) 2=b2:=by
        simpa using bit_pack b0 b1 b2 false false false ⟨2,by decide⟩
      exact Bool.false_ne_true ((hb2.symm.trans (by simpa [hu] using hb)).symm.trans (by simpa [h2] using hdec))
  have nMask (lab:Fin 6 → Fin 12) (b0 b1 b2:Bool)
      (h0:b0=decide (lab 0∈S)) (h1:b1=decide (lab 1∈S))
      (h2:b2=decide (lab 2∈S)) (mask:Nat)
      (hm:mask=pack b0 b1 b2 false false false)
      (h6:∀ t:Fin 6,lab ⟨(t.val+3)%6,by have:=t.isLt; omega⟩=lab t+6)
      (t:Fin 6) (hbit:bit mask t.val=false)
      (hbit3:bit mask ((t.val+3)%6)=false):lab t∉S:=by
    have hi (k:Fin 6) (hor:k.val=0∨k.val=1∨k.val=2)
        (htk:t.val=(k.val+3)%6):lab t∉S:=by
      have hidx:(t.val+3)%6=k.val:=by have:=htk; omega
      have hlow:=outLow lab b0 b1 b2 h0 h1 h2 k hor (by simpa [hm,hidx] using hbit3)
      intro hs
      have hshift:lab t=lab k+6:=by
        have ht':t=⟨(k.val+3)%6,by have:=k.isLt; omega⟩:=Fin.ext (by simpa using htk)
        simpa [ht'] using h6 k
      exact hlow ((sflipI (lab k)).2 (by simpa [hshift] using hs))
    rcases fin6_eq t with ht|ht|ht|ht|ht|ht
    · exact outLow lab b0 b1 b2 h0 h1 h2 t (Or.inl ht) (by simpa [hm] using hbit)
    · exact outLow lab b0 b1 b2 h0 h1 h2 t (Or.inr (Or.inl ht)) (by simpa [hm] using hbit)
    · exact outLow lab b0 b1 b2 h0 h1 h2 t (Or.inr (Or.inr ht)) (by simpa [hm] using hbit)
    · exact hi 0 (Or.inl rfl) (by have:=ht; omega)
    · exact hi 1 (Or.inr (Or.inl rfl)) (by have:=ht; omega)
    · exact hi 2 (Or.inr (Or.inr rfl)) (by have:=ht; omega)
  have slots (bad:Nat → Nat → Bool) (Aset:Finset (Fin 12)) (eMask oMask:Nat)
      (inE:∀ t:Fin 6,bit eMask t.val=true → eLab t∈Aset)
      (inO:∀ t:Fin 6,bit oMask t.val=true → oLab t∈Aset)
      (gate:∀ x y:Fin 12,x∈Aset → y∈S → bad x.val y.val=false)
      (side:Nat) (_hside:side<2) (mask:Nat) (_hm8:mask<8) (b0 b1 b2:Bool)
      (hm:mask=pack b0 b1 b2 false false false) (lab:Fin 6 → Fin 12)
      (hsL:∀ u:Fin 6,sLab side u.val=(lab u).val)
      (h0:b0=decide (lab 0∈S)) (h1:b1=decide (lab 1∈S))
      (h2:b2=decide (lab 2∈S)) :
      (∀ t u:Fin 6,bit eMask t.val=true → bit mask u.val=true →
          bad (2*t.val) (sLab side u.val)=false) ∧
        (∀ t u:Fin 6,bit oMask t.val=true → bit mask u.val=true →
          bad (2*t.val+1) (sLab side u.val)=false):=by
    refine ⟨?_,?_⟩
    · intro t u ht hu
      have hs:=inLow lab b0 b1 b2 h0 h1 h2 u (by simpa [hm] using hu)
      simpa [eEq t,hsL u] using gate (eLab t) (lab u) (inE t ht) hs
    · intro t u ht hu
      have hs:=inLow lab b0 b1 b2 h0 h1 h2 u (by simpa [hm] using hu)
      simpa [oEq t,hsL u] using gate (oLab t) (lab u) (inO t ht) hs
  have dieE (de:Nat)
      (nOf:∀ t:Fin 6,bit de t.val=false → bit de ((t.val+3)%6)=false → eLab t∉S)
      (t:Fin 6) (hc:covered ae fe de t.val=false):False:=by
    have hall:=orsF _ _ _ _ _ _ hc
    exact dead (eLab t) (notAE t hall.1)
      (by simpa [e10 t] using notAE ⟨(t.val+5)%6,by have:=t.isLt; omega⟩ hall.2.1)
      (notFE t hall.2.2.1)
      (by simpa [e8s t] using notFE ⟨(t.val+4)%6,by have:=t.isLt; omega⟩ hall.2.2.2.1)
      (nOf t hall.2.2.2.2.1 hall.2.2.2.2.2)
  have dieO (do_:Nat)
      (nOf:∀ t:Fin 6,bit do_ t.val=false → bit do_ ((t.val+3)%6)=false → oLab t∉S)
      (t:Fin 6) (hc:covered ao fo do_ t.val=false):False:=by
    have hall:=orsF _ _ _ _ _ _ hc
    exact dead (oLab t) (notAO t hall.1)
      (by simpa [o10 t] using notAO ⟨(t.val+5)%6,by have:=t.isLt; omega⟩ hall.2.1)
      (notFO t hall.2.2.1)
      (by simpa [o8s t] using notFO ⟨(t.val+4)%6,by have:=t.isLt; omega⟩ hall.2.2.2.1)
      (nOf t hall.2.2.2.2.1 hall.2.2.2.2.2)
  rcases noMix with hEno|hOno
  · let b0:Bool:=decide (oLab 0∈S)
    let b1:Bool:=decide (oLab 1∈S)
    let b2:Bool:=decide (oLab 2∈S)
    let mask:=pack b0 b1 b2 false false false
    have hm8:mask<8:=packLow b0 b1 b2
    have hAS:asOk ae ao 1 mask=true:=by
      have h:=slots asBad A ae ao inAE inAO asGate 1 (by decide) mask hm8 b0 b1 b2 rfl oLab sEq1 rfl rfl rfl
      exact asFrom ⟨ae,pack_lt _ _ _ _ _ _⟩ ⟨ao,pack_lt _ _ _ _ _ _⟩ ⟨1,by decide⟩ ⟨mask,hm8⟩ h.1 h.2
    have hFS:fsOk fe fo 1 mask=true:=by
      have h:=slots fsBad F fe fo inFE inFO fsGate 1 (by decide) mask hm8 b0 b1 b2 rfl oLab sEq1 rfl rfl rfl
      exact fsFrom ⟨fe,pack_lt _ _ _ _ _ _⟩ ⟨fo,pack_lt _ _ _ _ _ _⟩ ⟨1,by decide⟩ ⟨mask,hm8⟩ h.1 h.2
    exact False.elim (burst 0 mask 1 mask (by decide) hm8 rfl rfl hAS hFS
      (fun t hc=>dieE 0 (fun t _ _ hs=>hEno ⟨t,hs⟩) t hc)
      (fun t hc=>dieO mask (nMask oLab b0 b1 b2 rfl rfl rfl mask rfl lab6o) t hc))
  · let b0:Bool:=decide (eLab 0∈S)
    let b1:Bool:=decide (eLab 1∈S)
    let b2:Bool:=decide (eLab 2∈S)
    let mask:=pack b0 b1 b2 false false false
    have hm8:mask<8:=packLow b0 b1 b2
    have hAS:asOk ae ao 0 mask=true:=by
      have h:=slots asBad A ae ao inAE inAO asGate 0 (by decide) mask hm8 b0 b1 b2 rfl eLab sEq0 rfl rfl rfl
      exact asFrom ⟨ae,pack_lt _ _ _ _ _ _⟩ ⟨ao,pack_lt _ _ _ _ _ _⟩ ⟨0,by decide⟩ ⟨mask,hm8⟩ h.1 h.2
    have hFS:fsOk fe fo 0 mask=true:=by
      have h:=slots fsBad F fe fo inFE inFO fsGate 0 (by decide) mask hm8 b0 b1 b2 rfl eLab sEq0 rfl rfl rfl
      exact fsFrom ⟨fe,pack_lt _ _ _ _ _ _⟩ ⟨fo,pack_lt _ _ _ _ _ _⟩ ⟨0,by decide⟩ ⟨mask,hm8⟩ h.1 h.2
    exact False.elim (burst mask 0 0 mask (by decide) hm8 rfl rfl hAS hFS
      (fun t hc=>dieE mask (nMask eLab b0 b1 b2 rfl rfl rfl mask rfl lab6e) t hc)
      (fun t hc=>dieO 0 (fun t _ _ hs=>hOno ⟨t,hs⟩) t hc))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma shapeOf (S:Finset (Fin 11)) (h3:3≤S.card)
    (h2:∀ i:Fin 11,i∈S → i+2∉S) (h5:∀ i:Fin 11,i∈S → i+5∉S) :
    ∃ r:Fin 11,S={r,r+1,r+4}∨S={r,r+1,r+8}∨S={r,r+3,r+7} ∨
      S={r,r+1,r+4,r+8}:=by
  revert S h3 h2 h5; decide
private lemma fin11a (i:Fin 11) :
    i+11=i∧(i+5)+6=i∧(i+2)+9=i∧(i+2)+2=i+4 ∧
      (i+2)+5=i+7∧(i+2)+6=i+8∧(i+5)+2=i+7 ∧
      (i+5)+5=i+10∧(i+5)+9=i+3:=by
  revert i; decide
private lemma missW (r:Fin 11) :
    r+2≠r∧r+2≠r+1∧r+2≠r+4∧r+2≠r+8 ∧
      r+5≠r∧r+5≠r+3∧r+5≠r+7:=by
  revert r; decide
private lemma apex12 {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin:3<=G.minDegree) (hcard:Fintype.card V=12) {w:V} {c:G.Walk w w}
    (hc:c.IsCycle) (hlen:c.length=11) :
    ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
  classical
  let Goal:Prop:=∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k
  haveI:DecidableEq V:=Classical.typeDecidableEq V
  let p:=c.take 10
  have hp:p.IsPath:=hc.isPath_take (by omega)
  have hplen:p.length=10:=by simp [p,Walk.take_length,hlen]
  let vert (i:Fin 11):V:=p.getVert i.val
  have hclose:G.Adj (p.getVert 10) (p.getVert 0):=by
    have h11:c.getVert 11=c.getVert 0:=by
      rw [show (11:ℕ)=c.length from hlen.symm,c.getVert_length,c.getVert_zero]
    simpa [p,Walk.take_getVert,h11] using c.adj_getVert_succ (i:=10) (by omega)
  have edge1 (i:Fin 11):G.Adj (vert i) (vert (i+1)):=by
    by_cases hi:i.val=10
    · have hi':i=10:=Fin.ext (by simpa using hi)
      have h1:i+1=0:=by apply Fin.ext; rw [hi',Fin.val_add]; omega
      simpa [vert,hi',h1] using hclose
    · have hs:(i+1).val=i.val+1:=by rw [Fin.val_add]; have:=i.isLt; omega
      simpa [vert,hs] using p.adj_getVert_succ (i:=i.val) (by have:=i.isLt; simp [hplen]; omega)
  have vert_inj {i j:Fin 11} (h:vert i=vert j):i=j:=by
    apply Fin.ext
    exact hp.getVert_injOn (by simp [Set.mem_setOf_eq,hplen]; omega)
      (by simp [Set.mem_setOf_eq,hplen]; omega) (by simpa [vert] using h)
  have vne {i j:Fin 11} (h:i≠j):vert i≠vert j:=fun e=>h (vert_inj e)
  have ndMap (o:List (Fin 11)) (ho:o.Nodup):(o.map vert).Nodup :=
    List.Nodup.map_on (fun _ _ _ _ h=>vert_inj h) ho
  have C4 {v0 v1 v2 v3:V} (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3)
      (h30:G.Adj v3 v0) (h02:v0≠v2) (h13:v1≠v3) :
      Goal:=by
    obtain ⟨v,w,hw,hl⟩:=e4 h01 h12 h23 h30 h02 h13
    exact ⟨2,v,w,by decide,hw,by rw [hl]; decide⟩
  have C8 {v0 v1 v2 v3 v4 v5 v6 v7:V}
      (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3) (h34:G.Adj v3 v4)
      (h45:G.Adj v4 v5) (h56:G.Adj v5 v6) (h67:G.Adj v6 v7) (h70:G.Adj v7 v0)
      (hn:([v0,v1,v2,v3,v4,v5,v6,v7]:List V).Nodup) :
      Goal:=by
    obtain ⟨v,w,hw,hl⟩:=e8 h01 h12 h23 h34 h45 h56 h67 h70 hn
    exact ⟨3,v,w,by decide,hw,by rw [hl]; decide⟩
  have ndShift (i:Fin 11) (o:List (Fin 11)) (ho:o.Nodup:=by decide) :
      ((o.map (fun s=>i+s)).map vert).Nodup :=
    ndMap _ (List.Nodup.map_on (fun x _ y _ h=>addCancel i x y h) ho)
  have e (a b:Fin 11) (h:a+1=b:=by simpa):G.Adj (vert a) (vert b):=by
    simpa [h] using edge1 a
  have N (i n:Fin 11) (hn:n≠0:=by decide):vert i≠vert (i+n):=vne (neShift i n hn)
  have hon:c.support.dropLast.toFinset.card=11:=by
    rw [List.toFinset_card_of_nodup hc.nodup_dropLast_support,List.length_dropLast,c.length_support]
    omega
  have hu:∃ u,u∉c.support.dropLast:=by
    by_contra h
    have hsub:(Finset.univ:Finset V)⊆c.support.dropLast.toFinset:=by
      intro x _
      by_contra hx
      exact h ⟨x,by simpa [List.mem_toFinset] using hx⟩
    have:=Finset.card_le_card hsub
    simp [hcard,hon,Finset.card_univ] at this
  obtain ⟨u,hu⟩:=hu
  have hvmem (i:Fin 11):vert i∈c.support.dropLast:=by
    have hlt:i.val<c.support.dropLast.length:=by
      rw [List.length_dropLast,c.length_support]; omega
    rw [List.mem_iff_getElem]
    refine ⟨i.val,hlt,?_⟩
    simp only [vert]
    rw [Walk.take_getVert]
    rw [show min 10 i.val=i.val by have:=i.isLt; omega]
    rw [c.getVert_eq_support_getElem (by omega:i.val≤c.length)]
    exact List.getElem_dropLast hlt
  have ufresh (i:Fin 11):vert i≠u:=fun h=>hu (h▸hvmem i)
  have ndU (i:Fin 11) (o:List (Fin 11)) (ho:o.Nodup:=by decide) :
      (((o.map (fun s=>i+s)).map vert) ++ [u]).Nodup:=by
    refine List.Nodup.append (ndShift i o ho) (by simp) ?_
    rw [List.disjoint_left]
    intro x hx hxu
    simp only [List.mem_singleton] at hxu
    simp only [List.mem_map] at hx
    obtain ⟨a,_,ha⟩:=hx
    exact ufresh a (ha.trans hxu)
  have honly:c.support.dropLast.toFinset=Finset.univ.erase u:=by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hx':x∈c.support.dropLast:=by simpa [List.mem_toFinset] using hx
      exact Finset.mem_erase.mpr ⟨fun h=>hu (h▸hx'),Finset.mem_univ x⟩
    · have hcardE:(Finset.univ.erase u).card=11:=by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hcard]
      simp [hcardE,hon]
  have onC (x:V) (hxu:x≠u):∃ i:Fin 11,vert i=x:=by
    have hx:x∈c.support.dropLast:=by
      have hmem:x∈Finset.univ.erase u:=Finset.mem_erase.mpr ⟨hxu,Finset.mem_univ x⟩
      rw [← List.mem_toFinset,honly]
      exact hmem
    obtain ⟨n,hn,hx⟩:=List.mem_iff_getElem.mp hx
    have hn11:n<11:=by rw [List.length_dropLast,c.length_support] at hn; omega
    refine ⟨⟨n,hn11⟩,?_⟩
    simp only [vert]
    rw [Walk.take_getVert]
    rw [show min 10 n=n by omega]
    rw [c.getVert_eq_support_getElem (by omega:n≤c.length)]
    rw [← List.getElem_dropLast hn]
    exact hx
  let S:Finset (Fin 11):=Finset.univ.filter fun i=>G.Adj u (vert i)
  have au (i:Fin 11) (hi:i∈S):G.Adj (vert i) u:=((Finset.mem_filter.mp hi).2).symm
  have memS (x:V) (hx:x∈nbh G u):∃ i∈S,vert i=x:=by
    have hxadj:G.Adj u x:=(mNb G u x).mp hx
    have hxu:x≠u:=hxadj.ne.symm
    obtain ⟨i,hi⟩:=onC x hxu
    refine ⟨i,?_,hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hi] using hxadj⟩
  have hS3:3≤S.card:=by
    have hdeg:3≤(nbh G u).card:=by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hmin.trans (G.minDegree_le_degree u)
    have himg:((S.image fun i=>vert i).card)=S.card :=
      Finset.card_image_of_injective _ (fun _ _ h=>vert_inj h)
    have hsub:nbh G u⊆S.image (fun i=>vert i):=by
      intro x hx
      obtain ⟨i,hi,hiv⟩:=memS x hx
      exact Finset.mem_image.mpr ⟨i,hi,hiv⟩
    have hle:=Finset.card_le_card hsub
    rw [himg] at hle
    omega
  by_cases h3:∃ i:Fin 11,G.Adj (vert i) (vert (i+3))
  · obtain ⟨i,hi⟩:=h3
    exact C4 (e i (i+1)) (e (i+1) (i+2)) (e (i+2) (i+3)) hi.symm
      (by simpa using N i 2) (by simpa using N (i+1) 2)
  by_cases h4:∃ i:Fin 11,G.Adj (vert i) (vert (i+4))
  · obtain ⟨i,hi⟩:=h4
    exact C8 (e (i+4) (i+5)) (e (i+5) (i+6)) (e (i+6) (i+7)) (e (i+7) (i+8))
      (e (i+8) (i+9)) (e (i+9) (i+10)) (e (i+10) i ((cycShift i).2.2.2.2.1))
      hi (by simpa using ndShift i [4,5,6,7,8,9,10,0])
  by_cases hp2:∃ i:Fin 11,i∈S∧i+2∈S
  · obtain ⟨i,hi,hi2⟩:=hp2
    exact C4 (e i (i+1)) (e (i+1) (i+2)) (au (i+2) hi2) ((au i hi).symm)
      (by simpa using N i 2) (ufresh (i+1))
  by_cases hp5:∃ i:Fin 11,i∈S∧i+5∈S
  · obtain ⟨i,hi,hi5⟩:=hp5
    have hop:(i+5)+6=i:=(fin11a i).2.1
    exact C8 (e (i+5) (i+6)) (e (i+6) (i+7)) (e (i+7) (i+8)) (e (i+8) (i+9))
      (e (i+9) (i+10)) (e (i+10) i ((cycShift i).2.2.2.2.1)) (au i hi) ((au (i+5) hi5).symm)
      (by simpa [hop] using ndU (i+5) [0,1,2,3,4,5,6])
  have h2s:∀ i:Fin 11,i∈S → i+2∉S:=fun i hi h=>hp2 ⟨i,hi,h⟩
  have h5s:∀ i:Fin 11,i∈S → i+5∉S:=fun i hi h=>hp5 ⟨i,hi,h⟩
  obtain ⟨r,hr⟩:=shapeOf S hS3 h2s h5s
  have kill (q:Fin 11) (hnu:¬ G.Adj (vert q) u)
      (hn2:¬ G.Adj (vert q) (vert (q+2))) (hn5:¬ G.Adj (vert q) (vert (q+5)))
      (hn6:¬ G.Adj (vert q) (vert (q+6))) (hn9:¬ G.Adj (vert q) (vert (q+9))):False:=by
    have hdegj:3≤G.degree (vert q):=hmin.trans (G.minDegree_le_degree (vert q))
    have hsub:nbh G (vert q)⊆({vert (q+1),vert (q+10)}:Finset V):=by
      intro x hx
      have hadj:G.Adj (vert q) x:=(mNb G (vert q) x).mp hx
      by_cases hxu:x=u
      · exact (hnu (hxu▸hadj)).elim
      obtain ⟨j,hj⟩:=onC x hxu
      have ha:G.Adj (vert q) (vert j):=hj.symm▸hadj
      let d:=j-q
      have hj_add:j=q+d:=(subAdd q j).symm
      have hd0:d≠0:=fun h=>ha.ne (congrArg vert (by simpa [h] using hj_add)).symm
      have hd:d.val=1∨d.val=2∨d.val=3∨d.val=4∨d.val=5∨d.val=6 ∨
          d.val=7∨d.val=8∨d.val=9∨d.val=10:=by
        have:=d.isLt
        have z:d.val≠0:=fun h=>hd0 (Fin.ext h)
        omega
      have dEq {n:ℕ} (hn:n<11) (h:d.val=n):j=q+⟨n,hn⟩:=by
        simpa [show d=⟨n,hn⟩ from Fin.ext (by simpa using h)] using hj_add
      have adj {n:ℕ} (hn:n<11) (h:d.val=n):G.Adj (vert q) (vert (q+⟨n,hn⟩)):=by simpa [dEq hn h] using ha
      have atV {n:ℕ} (hn:n<11) (h:d.val=n):x=vert (q+⟨n,hn⟩):=hj.symm.trans (congrArg vert (dEq hn h))
      rcases hd with hd|hd|hd|hd|hd|hd|hd|hd|hd|hd
      · exact Finset.mem_insert.mpr (Or.inl (atV (by decide) hd))
      · exact (hn2 (by simpa using adj (by decide) hd)).elim
      · exact (h3 ⟨q,by simpa using adj (by decide) hd⟩).elim
      · exact (h4 ⟨q,by simpa using adj (by decide) hd⟩).elim
      · exact (hn5 (by simpa using adj (by decide) hd)).elim
      · exact (hn6 (by simpa using adj (by decide) hd)).elim
      · exact (h4 ⟨q+7,by simpa [(cycShift q).2.2.2.1] using (adj (by decide) hd).symm⟩).elim
      · exact (h3 ⟨q+8,by simpa [(cycShift q).2.2.1] using (adj (by decide) hd).symm⟩).elim
      · exact (hn9 (by simpa using adj (by decide) hd)).elim
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (atV (by decide) hd)))
    exact (fewN hdegj hsub).elim
  have outs (q:Fin 11) (hq:q∉S):¬ G.Adj (vert q) u:=by
    intro h
    exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)
  have ch {a b:Fin 11} (h:a=b) {x:V} (hab:G.Adj x (vert a)):G.Adj x (vert b):=by
    simpa [h] using hab
  have chR {a b:Fin 11} (h:a=b) {y:V} (hab:G.Adj (vert a) y):G.Adj (vert b) y:=by
    simpa [h] using hab
  have e10 (a:Fin 11):G.Adj (vert (a+10)) (vert a):=e (a+10) a ((cycShift a).2.2.2.2.1)
  have not3 (q a b c:Fin 11) (hS:S={a,b,c}) (ha:q≠a) (hb:q≠b) (hc:q≠c):q∉S:=by
    intro hq
    simp only [hS,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with hq|hq|hq
    · exact ha hq
    · exact hb hq
    · exact hc hq
  have not4 (q a b c d:Fin 11) (hS:S={a,b,c,d}) (ha:q≠a) (hb:q≠b) (hc:q≠c)
      (hd:q≠d):q∉S:=by
    intro hq
    simp only [hS,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with hq|hq|hq|hq
    · exact ha hq
    · exact hb hq
    · exact hc hq
    · exact hd hq
  have go (q:Fin 11) (hq:q∉S) (k2:G.Adj (vert q) (vert (q+2)) → Goal)
      (k5:G.Adj (vert q) (vert (q+5)) → Goal) (k6:G.Adj (vert q) (vert (q+6)) → Goal)
      (k9:G.Adj (vert q) (vert (q+9)) → Goal):Goal:=by
    by_cases h2:G.Adj (vert q) (vert (q+2))
    · exact k2 h2
    · by_cases h5:G.Adj (vert q) (vert (q+5))
      · exact k5 h5
      · by_cases h6:G.Adj (vert q) (vert (q+6))
        · exact k6 h6
        · by_cases h9:G.Adj (vert q) (vert (q+9))
          · exact k9 h9
          · exact (kill q (outs q hq) h2 h5 h6 h9).elim
  have h22:(r+2)+2=r+4:=(fin11a r).2.2.2.1
  have h25:(r+2)+5=r+7:=(fin11a r).2.2.2.2.1
  have h26:(r+2)+6=r+8:=(fin11a r).2.2.2.2.2.1
  have h29:(r+2)+9=r:=(fin11a r).2.2.1
  rcases hr with hS|hS|hS|hS
  · have ⟨m2r,m21,m24,_,_,_,_⟩:=missW r
    have qn:=not3 (r+2) r (r+1) (r+4) hS m2r m21 m24
    have s0:r∈S:=by simp [hS]
    have s1:r+1∈S:=by simp [hS]
    have s4:r+4∈S:=by simp [hS]
    exact go (r+2) qn
      (fun hch=>C4 (e (r+1) (r+2)) (ch h22 hch) (au (r+4) s4) ((au (r+1) s1).symm)
        (by simpa using N (r+1) 3) (ufresh (r+2)))
      (fun hch=>C8 (e r (r+1)) (e (r+1) (r+2)) (ch h25 hch) ((e (r+6) (r+7)).symm)
        ((e (r+5) (r+6)).symm) ((e (r+4) (r+5)).symm) (au (r+4) s4) ((au r s0).symm)
        (by simpa using ndU r [0,1,2,7,6,5,4]))
      (fun hch=>C8 (e10 r).symm ((e (r+9) (r+10)).symm) ((e (r+8) (r+9)).symm)
        (chR h26 hch.symm) (e (r+2) (r+3)) (e (r+3) (r+4)) (au (r+4) s4) ((au r s0).symm)
        (by simpa using ndU r [0,10,9,8,2,3,4]))
      (fun hch=>C4 (au r s0) ((au (r+1) s1).symm) (e (r+1) (r+2)) (ch h29 hch) (N r 1)
        ((ufresh (r+2)).symm))
  · have ⟨m2r,m21,_,m28,_,_,_⟩:=missW r
    have qn:=not3 (r+2) r (r+1) (r+8) hS m2r m21 m28
    have s0:r∈S:=by simp [hS]
    have s1:r+1∈S:=by simp [hS]
    have s8:r+8∈S:=by simp [hS]
    exact go (r+2) qn
      (fun hch=>C8 (e (r+1) (r+2)) (ch h22 hch) (e (r+4) (r+5)) (e (r+5) (r+6))
        (e (r+6) (r+7)) (e (r+7) (r+8)) (au (r+8) s8) ((au (r+1) s1).symm)
        (by simpa using ndU (r+1) [0,1,3,4,5,6,7]))
      (fun hch=>C8 (e10 r).symm ((e (r+9) (r+10)).symm) ((e (r+8) (r+9)).symm)
        ((e (r+7) (r+8)).symm) (chR h25 hch.symm) ((e (r+1) (r+2)).symm) (au (r+1) s1)
        ((au r s0).symm) (by simpa using ndU r [0,10,9,8,7,2,1]))
      (fun hch=>C4 (e (r+1) (r+2)) (ch h26 hch) (au (r+8) s8) ((au (r+1) s1).symm)
        (by simpa using N (r+1) 7) (ufresh (r+2)))
      (fun hch=>C4 (au r s0) ((au (r+1) s1).symm) (e (r+1) (r+2)) (ch h29 hch) (N r 1)
        ((ufresh (r+2)).symm))
  · have ⟨_,_,_,_,m5r,m53,m57⟩:=missW r
    have qn:=not3 (r+5) r (r+3) (r+7) hS m5r m53 m57
    have s0:r∈S:=by simp [hS]
    have s3:r+3∈S:=by simp [hS]
    have s7:r+7∈S:=by simp [hS]
    have h52:(r+5)+2=r+7:=(fin11a r).2.2.2.2.2.2.1
    have h55:(r+5)+5=r+10:=(fin11a r).2.2.2.2.2.2.2.1
    have h56:(r+5)+6=r:=(fin11a r).2.1
    have h59:(r+5)+9=r+3:=(fin11a r).2.2.2.2.2.2.2.2
    exact go (r+5) qn
      (fun hch=>C8 (e r (r+1)) (e (r+1) (r+2)) (e (r+2) (r+3)) (e (r+3) (r+4))
        (e (r+4) (r+5)) (ch h52 hch) (au (r+7) s7) ((au r s0).symm)
        (by simpa using ndU r [0,1,2,3,4,5,7]))
      (fun hch=>C8 (e (r+7) (r+8)) (e (r+8) (r+9)) (e (r+9) (r+10)) (chR h55 hch.symm)
        ((e (r+4) (r+5)).symm) ((e (r+3) (r+4)).symm) (au (r+3) s3) ((au (r+7) s7).symm)
        (by simpa using ndU r [7,8,9,10,5,4,3]))
      (fun hch=>C8 ((e (r+6) (r+7)).symm) ((e (r+5) (r+6)).symm) (ch h56 hch) (e r (r+1))
        (e (r+1) (r+2)) (e (r+2) (r+3)) (au (r+3) s3) ((au (r+7) s7).symm)
        (by simpa using ndU r [7,6,5,0,1,2,3]))
      (fun hch=>C8 (e r (r+1)) (e (r+1) (r+2)) (e (r+2) (r+3)) (chR h59 hch.symm)
        (e (r+5) (r+6)) (e (r+6) (r+7)) (au (r+7) s7) ((au r s0).symm)
        (by simpa using ndU r [0,1,2,3,5,6,7]))
  · have ⟨m2r,m21,m24,m28,_,_,_⟩:=missW r
    have qn:=not4 (r+2) r (r+1) (r+4) (r+8) hS m2r m21 m24 m28
    have s0:r∈S:=by simp [hS]
    have s1:r+1∈S:=by simp [hS]
    have s4:r+4∈S:=by simp [hS]
    have s8:r+8∈S:=by simp [hS]
    exact go (r+2) qn
      (fun hch=>C4 (e (r+1) (r+2)) (ch h22 hch) (au (r+4) s4) ((au (r+1) s1).symm)
        (by simpa using N (r+1) 3) (ufresh (r+2)))
      (fun hch=>C8 (e r (r+1)) (e (r+1) (r+2)) (ch h25 hch) ((e (r+6) (r+7)).symm)
        ((e (r+5) (r+6)).symm) ((e (r+4) (r+5)).symm) (au (r+4) s4) ((au r s0).symm)
        (by simpa using ndU r [0,1,2,7,6,5,4]))
      (fun hch=>C4 (e (r+1) (r+2)) (ch h26 hch) (au (r+8) s8) ((au (r+1) s1).symm)
        (by simpa using N (r+1) 7) (ufresh (r+2)))
      (fun hch=>C4 (au r s0) ((au (r+1) s1).symm) (e (r+1) (r+2)) (ch h29 hch) (N r 1)
        ((ufresh (r+2)).symm))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma scanLo:loopFe 32=true:=by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma scanHi:seg 32 32=true:=by decide
private lemma cat (s n:Nat):loopFe (s+n)=(seg s n && loopFe s):=by
 induction n with
  |zero => rw [Nat.add_zero, seg, Bool.true_and]
  |succ n ih => rw [Nat.add_succ, loopFe, seg, ih, Bool.and_assoc]
private lemma feOf:loopFe 64=true:=by rw [cat 32 32, scanHi, scanLo]; decide
private lemma cyc12 {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
 (hmin:3<=G.minDegree) (hcard:Fintype.card V<=12) :
 ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
 by_cases h11:Fintype.card V<=11
 · exact cyc11 G hmin h11
 · have h12:Fintype.card V=12:=by omega
   by_cases hshort:∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=10
   · exact cyc10 G hmin hshort
   · obtain ⟨w,c,hc,hgt⟩:=longC G hshort
     have hle:=by simpa [List.length_dropLast,c.length_support,h12] using
      hc.nodup_dropLast_support.length_le_card
     by_cases hlen:c.length=12
     · exact ham12 G hmin h12 hc hlen feOf
     · exact apex12 G hmin h12 hc (by omega)
def H1 : Prop :=
 ∀ (V:Type) (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj],3≤G.minDegree → ((∀ u v:V,G.edist u v≤3)∨(∃ v:V,((nbh G v).filter (fun a=>2≤((nbh G v).filter (fun b=>G.Adj a b)).card)).card > 0)∨(4≤G.minDegree∧∀ v a b c:V,G.Adj v a → G.Adj v b → G.Adj v c → a≠b → a≠c → b≠c → G.Adj a b∨G.Adj a c∨G.Adj b c)∨((∀ v a b c:V,G.Adj v a → G.Adj v b → G.Adj v c → a≠b → a≠c → b≠c → G.Adj a b∨G.Adj a c∨G.Adj b c)∧(∃ (w:V) (c:G.Walk w w) (k:ℕ),c.IsCycle∧4≤c.length∧2≤k∧c.length≤2^k∧2^k≤c.length+(c.length+1)/2∧∀ (w':V) (c':G.Walk w' w'),c'.IsCycle → 4≤c'.length → c.length≤c'.length))∨(∃ (w:V) (c:G.Walk w w) (k:ℕ) (U:Finset ℕ) (z:ℕ → V),c.IsCycle∧2≤k∧c.length<2^k∧2^k < 2*c.length∧U.card=2^k-c.length∧(∀ i∈U,i < c.length)∧(∀ i∈U,∀ j∈U,z i=z j → i=j)∧(∀ i∈U,(∀ n,n≤c.length → z i≠c.getVert n)∧G.Adj (c.getVert i) (z i)∧G.Adj (z i) (c.getVert ((i+1)%c.length))))∨(∃ (w:V) (c:G.Walk w w) (k i:ℕ) (q:G.Walk (c.getVert i) w),c.IsCycle∧q.IsPath∧2≤k∧i < c.length∧i+q.length=2^k∧(2^k < c.length∨1 < q.length)∧∀ n,0 < n → n < q.length → q.getVert n∉c.support)∨(∃v:V,((nbh G v×ˢFinset.univ).filter (fun p=>G.Adj p.1 p.2)).card-((nbh G v×ˢnbh G v).filter (fun p=>G.Adj p.1 p.2)).card>Fintype.card V-1)∨(∀ (w:V) (c:G.Walk w w),c.IsCycle → c.length≤10)∨(Fintype.card V≤12)) → ∃ (k:ℕ) (v:V) (c:G.Walk v v),2≤k∧c.IsCycle∧c.length=2^k
def H2 : Prop :=
 ∀ (V:Type) (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj],3≤G.minDegree→(∀ (a:V) (S:Set V),a∈S→(∃ x∈S,x≠a)→(∃ y:V,y∉S)→∃ x∈S,x≠a∧∃ y∉S,G.Adj x y)→¬ (∀ u v:V,∃ p:G.Walk u v,p.length≤2)→¬ ((∀ u v:V,G.edist u v≤3)∨(∃ v:V,((nbh G v).filter (fun a=>2≤((nbh G v).filter (fun b=>G.Adj a b)).card)).card > 0)∨(4≤G.minDegree∧∀ v a b c:V,G.Adj v a→G.Adj v b→G.Adj v c→a≠b→a≠c→b≠c→G.Adj a b∨G.Adj a c∨G.Adj b c)∨((∀ v a b c:V,G.Adj v a→G.Adj v b→G.Adj v c→a≠b→a≠c→b≠c→G.Adj a b∨G.Adj a c∨G.Adj b c)∧(∃ (w:V) (c:G.Walk w w) (k:ℕ),c.IsCycle∧4≤c.length∧2≤k∧c.length≤2^k∧2^k≤c.length+(c.length+1)/2∧∀ (w':V) (c':G.Walk w' w'),c'.IsCycle→4≤c'.length→c.length≤c'.length))∨(∃ (w:V) (c:G.Walk w w) (k:ℕ) (U:Finset ℕ) (z:ℕ→V),c.IsCycle∧2≤k∧c.length<2^k∧2^k < 2*c.length∧U.card=2^k-c.length∧(∀ i∈U,i < c.length)∧(∀ i∈U,∀ j∈U,z i=z j→i=j)∧(∀ i∈U,(∀ n,n≤c.length→z i≠c.getVert n)∧G.Adj (c.getVert i) (z i)∧G.Adj (z i) (c.getVert ((i+1)%c.length))))∨(∃ (w:V) (c:G.Walk w w) (k i:ℕ) (q:G.Walk (c.getVert i) w),c.IsCycle∧q.IsPath∧2≤k∧i < c.length∧i+q.length=2^k∧(2^k<c.length∨1<q.length)∧∀ n,0 < n→n < q.length→q.getVert n∉c.support)∨(∃v:V,((nbh G v×ˢFinset.univ).filter (fun p=>G.Adj p.1 p.2)).card-((nbh G v×ˢnbh G v).filter (fun p=>G.Adj p.1 p.2)).card>Fintype.card V-1)∨(∀(w:V)(c:G.Walk w w),c.IsCycle→c.length≤10)∨(Fintype.card V≤12))→∃ (k:ℕ) (v:V) (c:G.Walk v v),2≤k∧c.IsCycle∧c.length=2^k
theorem degree_four_diameter_three
    {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg:4<=G.minDegree) (hdist:∀ u v:V,G.edist u v<=3) :
    ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
  obtain ⟨v,c,hc,hlen|hlen⟩ :=
    cyc48 G hdeg hdist
  · exact ⟨2,v,c,by decide,hc,by rw [hlen]; decide⟩
  · exact ⟨3,v,c,by decide,hc,by rw [hlen]; decide⟩
theorem edist_le_three
    {V:Type} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin:3<=G.minDegree) (hdist:∀ u v:V,G.edist u v<=3) :
    ∃ (k:ℕ) (v:V) (c:G.Walk v v),2<=k/\c.IsCycle/\c.length=2^k:=by
  classical
  by_cases h4:4<=G.minDegree
  · exact degree_four_diameter_three G h4 hdist
  · by_cases htri:∀ u v:V,G.Adj u v->∃ t:V,G.Adj u t/\G.Adj v t
    · have hne:Nonempty V:=by
        by_contra hempty
        haveI:IsEmpty V:=not_nonempty_iff.mp hempty
        haveI:Subsingleton V:=⟨fun u=>isEmptyElim u⟩
        have:G.minDegree=0:=G.minDegree_of_subsingleton
        omega
      obtain ⟨x,hx⟩:=G.exists_minimal_degree_vertex
      have h3:G.degree x=3:=by
        have hmin3:G.minDegree=3:=by omega
        omega
      obtain ⟨v,c,hc,hlen⟩:=c4_of_degree_three_triangulated h3 htri
      exact ⟨2,v,c,by decide,hc,by rw [hlen]; decide⟩
    · have hex:∃ u v:V,G.Adj u v/\∀ t:V,¬ (G.Adj u t/\G.Adj v t):=by
        by_contra hnone
        exact htri (by
          intro u v huv
          by_contra hno
          exact hnone ⟨u,v,huv,fun t ht=>hno ⟨t,ht⟩⟩)
      obtain ⟨u,v,huv,hnotri⟩:=hex
      have hdu:3<=G.degree u:=le_trans hmin (G.minDegree_le_degree u)
      have hdv:3<=G.degree v:=le_trans hmin (G.minDegree_le_degree v)
      have hdegA:∀ x:V,G.Adj u x->x≠v->3<=G.degree x :=
        fun x _ _=>le_trans hmin (G.minDegree_le_degree x)
      have hdegB:∀ x:V,G.Adj v x->x≠u->3<=G.degree x :=
        fun x _ _=>le_trans hmin (G.minDegree_le_degree x)
      obtain ⟨w,c,hc,hlen|hlen⟩ :=
        exists_cycle_four_or_eight_of_two_partner_sides G hdist huv hdu hdv
          hdegA hdegB hnotri
      · exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
      · exact ⟨3,w,c,by decide,hc,by rw [hlen]; decide⟩
theorem degree_or_triangles:H1:=by
  intro V G _ _ hmin hsplit
  classical
  rcases hsplit with hdist|⟨v,hfork⟩|⟨h4,hclaw⟩ |
      ⟨hclaw,w,c,k,hc,hs4,hk,hle,hwindow,hshortest⟩ |
      ⟨w,c,k,U,z,hc,hk,hle,hroom,hcard,hU,hzinj,hz⟩ |
      ⟨w,c,k,i,q,hc,hq,hk,hi,hlen,hproper,hoff⟩|⟨v,hpigeon⟩|hshort|hcard
  · exact edist_le_three G hmin hdist
  · obtain ⟨w,c,hc,hlen⟩:=wedge4 hfork
    exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
  · exact claw4 h4 hclaw
  · exact clawS hmin hclaw c hc k hk hs4 hle hwindow hshortest
  · exact privA c hc k hk (le_of_lt hle) hroom U z hcard hU hzinj hz
  · exact oneEar c hc k i hk hi q hq hlen hproper hoff
  · obtain ⟨w,c,hc,hlen⟩:=pigeon4 hpigeon
    exact ⟨2,w,c,by decide,hc,by rw [hlen]; decide⟩
  · exact cyc10 G hmin hshort
  · exact cyc12 G hmin hcard
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro high rest V G _ _ hdeg hcut hfar
  classical
  by_cases hstrong :
      (∀ u v:V,G.edist u v<=3) \/ (∃ v:V,((nbh G v).filter (fun a=>2<=((nbh G v).filter (fun b=>G.Adj a b)).card)).card > 0) \/ (4<=G.minDegree /\ ∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c -> a≠b->a≠c->b≠c -> G.Adj a b\/G.Adj a c\/G.Adj b c) \/ ((∀ v a b c:V,G.Adj v a->G.Adj v b->G.Adj v c -> a≠b->a≠c->b≠c -> G.Adj a b\/G.Adj a c\/G.Adj b c) /\ (∃ (w:V) (c:G.Walk w w) (k:ℕ),c.IsCycle/\4<=c.length /\ 2<=k/\c.length<=2^k /\ 2^k<=c.length+(c.length+1)/2 /\ ∀ (w':V) (c':G.Walk w' w'),c'.IsCycle->4<=c'.length -> c.length<=c'.length)) \/ (∃ (w:V) (c:G.Walk w w) (k:ℕ) (U:Finset ℕ) (z:ℕ->V), c.IsCycle/\2<=k/\c.length<2^k/\2^k<2*c.length /\ U.card=2^k-c.length/\(∀ i∈U,i < c.length) /\ (∀ i∈U,∀ j∈U,z i=z j->i=j) /\ (∀ i∈U,(∀ n,n<=c.length->z i≠c.getVert n) /\ G.Adj (c.getVert i) (z i) /\ G.Adj (z i) (c.getVert ((i+1)%c.length)))) \/ (∃ (w:V) (c:G.Walk w w) (k i:ℕ) (q:G.Walk (c.getVert i) w), c.IsCycle/\q.IsPath/\2<=k/\i<c.length/\i+q.length=2^k /\ (2^k < c.length\/1 < q.length) /\ ∀ n,0 < n->n < q.length->q.getVert n∉c.support) \/ (∃ v:V, ((nbh G v ×ˢ Finset.univ).filter (fun p=>G.Adj p.1 p.2)).card - ((nbh G v ×ˢ nbh G v).filter (fun p=>G.Adj p.1 p.2)).card > Fintype.card V-1) \/ (∀ (w:V) (c:G.Walk w w),c.IsCycle->c.length<=10) \/ (Fintype.card V<=12)
  · exact high V G hdeg hstrong
  · exact rest V G hdeg hcut hfar hstrong
end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
