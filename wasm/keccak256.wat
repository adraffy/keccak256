(module
  (memory (export "memory") 1)
  (func (export "hash") (param $len i32) (param $mode i32)
    (local $a0 i64) (local $a1 i64) (local $a2 i64) (local $a3 i64) (local $a4 i64) (local $a5 i64) (local $a6 i64) (local $a7 i64)
    (local $a8 i64) (local $a9 i64) (local $a10 i64) (local $a11 i64) (local $a12 i64) (local $a13 i64) (local $a14 i64) (local $a15 i64)
    (local $a16 i64) (local $a17 i64) (local $a18 i64) (local $a19 i64) (local $a20 i64) (local $a21 i64) (local $a22 i64) (local $a23 i64)
    (local $a24 i64) (local $b0 i64) (local $b1 i64) (local $b2 i64) (local $b3 i64) (local $b4 i64) (local $b5 i64) (local $b6 i64)
    (local $b7 i64) (local $b8 i64) (local $b9 i64) (local $b10 i64) (local $b11 i64) (local $b12 i64) (local $b13 i64) (local $b14 i64)
    (local $b15 i64) (local $b16 i64) (local $b17 i64) (local $b18 i64) (local $b19 i64) (local $b20 i64) (local $b21 i64) (local $b22 i64)
    (local $b23 i64) (local $b24 i64) (local $c0 i64) (local $c1 i64) (local $c2 i64) (local $c3 i64) (local $c4 i64) (local $d i64)
    (local $p i32) (local $end i32) (local $r i32)
    local.get $mode
    i32.const 1
    i32.and
    if ;; @0
      i32.const 0
      i64.load
      local.set $a0
      i32.const 0
      i64.load offset=8
      local.set $a1
      i32.const 0
      i64.load offset=16
      local.set $a2
      i32.const 0
      i64.load offset=24
      local.set $a3
      i32.const 0
      i64.load offset=32
      local.set $a4
      i32.const 0
      i64.load offset=40
      local.set $a5
      i32.const 0
      i64.load offset=48
      local.set $a6
      i32.const 0
      i64.load offset=56
      local.set $a7
      i32.const 0
      i64.load offset=64
      local.set $a8
      i32.const 0
      i64.load offset=72
      local.set $a9
      i32.const 0
      i64.load offset=80
      local.set $a10
      i32.const 0
      i64.load offset=88
      local.set $a11
      i32.const 0
      i64.load offset=96
      local.set $a12
      i32.const 0
      i64.load offset=104
      local.set $a13
      i32.const 0
      i64.load offset=112
      local.set $a14
      i32.const 0
      i64.load offset=120
      local.set $a15
      i32.const 0
      i64.load offset=128
      local.set $a16
      i32.const 0
      i64.load offset=136
      local.set $a17
      i32.const 0
      i64.load offset=144
      local.set $a18
      i32.const 0
      i64.load offset=152
      local.set $a19
      i32.const 0
      i64.load offset=160
      local.set $a20
      i32.const 0
      i64.load offset=168
      local.set $a21
      i32.const 0
      i64.load offset=176
      local.set $a22
      i32.const 0
      i64.load offset=184
      local.set $a23
      i32.const 0
      i64.load offset=192
      local.set $a24
    end
    i32.const 512
    local.set $p
    local.get $len
    i32.const 512
    i32.add
    local.set $end
    local.get $mode
    i32.const 2
    i32.and
    i32.eqz
    if ;; @0
      local.get $end
      local.get $len
      i32.const 136
      i32.rem_u
      i32.sub
      i32.const 136
      i32.add
      local.set $r
      local.get $end
      i32.const 0
      local.get $r
      local.get $end
      i32.sub
      memory.fill
      local.get $end
      i32.const 1
      i32.store8
      local.get $r
      i32.const 1
      i32.sub
      local.tee $end
      local.get $end
      i32.load8_u
      i32.const 128
      i32.or
      i32.store8
      local.get $r
      local.set $end
    end
    block ;; @0
      loop ;; @1
        local.get $p
        local.get $end
        i32.ge_u
        br_if 1 (;@0;)
        local.get $a0
        local.get $p
        i64.load
        i64.xor
        local.set $a0
        local.get $a1
        local.get $p
        i64.load offset=8
        i64.xor
        local.set $a1
        local.get $a2
        local.get $p
        i64.load offset=16
        i64.xor
        local.set $a2
        local.get $a3
        local.get $p
        i64.load offset=24
        i64.xor
        local.set $a3
        local.get $a4
        local.get $p
        i64.load offset=32
        i64.xor
        local.set $a4
        local.get $a5
        local.get $p
        i64.load offset=40
        i64.xor
        local.set $a5
        local.get $a6
        local.get $p
        i64.load offset=48
        i64.xor
        local.set $a6
        local.get $a7
        local.get $p
        i64.load offset=56
        i64.xor
        local.set $a7
        local.get $a8
        local.get $p
        i64.load offset=64
        i64.xor
        local.set $a8
        local.get $a9
        local.get $p
        i64.load offset=72
        i64.xor
        local.set $a9
        local.get $a10
        local.get $p
        i64.load offset=80
        i64.xor
        local.set $a10
        local.get $a11
        local.get $p
        i64.load offset=88
        i64.xor
        local.set $a11
        local.get $a12
        local.get $p
        i64.load offset=96
        i64.xor
        local.set $a12
        local.get $a13
        local.get $p
        i64.load offset=104
        i64.xor
        local.set $a13
        local.get $a14
        local.get $p
        i64.load offset=112
        i64.xor
        local.set $a14
        local.get $a15
        local.get $p
        i64.load offset=120
        i64.xor
        local.set $a15
        local.get $a16
        local.get $p
        i64.load offset=128
        i64.xor
        local.set $a16
        i32.const 0
        local.set $r
        loop ;; @2
          local.get $a0
          local.get $a5
          i64.xor
          local.get $a10
          i64.xor
          local.get $a15
          i64.xor
          local.get $a20
          i64.xor
          local.set $c0
          local.get $a1
          local.get $a6
          i64.xor
          local.get $a11
          i64.xor
          local.get $a16
          i64.xor
          local.get $a21
          i64.xor
          local.set $c1
          local.get $a2
          local.get $a7
          i64.xor
          local.get $a12
          i64.xor
          local.get $a17
          i64.xor
          local.get $a22
          i64.xor
          local.set $c2
          local.get $a3
          local.get $a8
          i64.xor
          local.get $a13
          i64.xor
          local.get $a18
          i64.xor
          local.get $a23
          i64.xor
          local.set $c3
          local.get $a4
          local.get $a9
          i64.xor
          local.get $a14
          i64.xor
          local.get $a19
          i64.xor
          local.get $a24
          i64.xor
          local.set $c4
          local.get $c4
          local.get $c1
          i64.const 1
          i64.rotl
          i64.xor
          local.set $d
          local.get $a0
          local.get $d
          i64.xor
          local.set $b0
          local.get $a5
          local.get $d
          i64.xor
          i64.const 36
          i64.rotl
          local.set $b16
          local.get $a10
          local.get $d
          i64.xor
          i64.const 3
          i64.rotl
          local.set $b7
          local.get $a15
          local.get $d
          i64.xor
          i64.const 41
          i64.rotl
          local.set $b23
          local.get $a20
          local.get $d
          i64.xor
          i64.const 18
          i64.rotl
          local.set $b14
          local.get $c0
          local.get $c2
          i64.const 1
          i64.rotl
          i64.xor
          local.set $d
          local.get $a1
          local.get $d
          i64.xor
          i64.const 1
          i64.rotl
          local.set $b10
          local.get $a6
          local.get $d
          i64.xor
          i64.const 44
          i64.rotl
          local.set $b1
          local.get $a11
          local.get $d
          i64.xor
          i64.const 10
          i64.rotl
          local.set $b17
          local.get $a16
          local.get $d
          i64.xor
          i64.const 45
          i64.rotl
          local.set $b8
          local.get $a21
          local.get $d
          i64.xor
          i64.const 2
          i64.rotl
          local.set $b24
          local.get $c1
          local.get $c3
          i64.const 1
          i64.rotl
          i64.xor
          local.set $d
          local.get $a2
          local.get $d
          i64.xor
          i64.const 62
          i64.rotl
          local.set $b20
          local.get $a7
          local.get $d
          i64.xor
          i64.const 6
          i64.rotl
          local.set $b11
          local.get $a12
          local.get $d
          i64.xor
          i64.const 43
          i64.rotl
          local.set $b2
          local.get $a17
          local.get $d
          i64.xor
          i64.const 15
          i64.rotl
          local.set $b18
          local.get $a22
          local.get $d
          i64.xor
          i64.const 61
          i64.rotl
          local.set $b9
          local.get $c2
          local.get $c4
          i64.const 1
          i64.rotl
          i64.xor
          local.set $d
          local.get $a3
          local.get $d
          i64.xor
          i64.const 28
          i64.rotl
          local.set $b5
          local.get $a8
          local.get $d
          i64.xor
          i64.const 55
          i64.rotl
          local.set $b21
          local.get $a13
          local.get $d
          i64.xor
          i64.const 25
          i64.rotl
          local.set $b12
          local.get $a18
          local.get $d
          i64.xor
          i64.const 21
          i64.rotl
          local.set $b3
          local.get $a23
          local.get $d
          i64.xor
          i64.const 56
          i64.rotl
          local.set $b19
          local.get $c3
          local.get $c0
          i64.const 1
          i64.rotl
          i64.xor
          local.set $d
          local.get $a4
          local.get $d
          i64.xor
          i64.const 27
          i64.rotl
          local.set $b15
          local.get $a9
          local.get $d
          i64.xor
          i64.const 20
          i64.rotl
          local.set $b6
          local.get $a14
          local.get $d
          i64.xor
          i64.const 39
          i64.rotl
          local.set $b22
          local.get $a19
          local.get $d
          i64.xor
          i64.const 8
          i64.rotl
          local.set $b13
          local.get $a24
          local.get $d
          i64.xor
          i64.const 14
          i64.rotl
          local.set $b4
          local.get $b0
          local.get $b1
          i64.const -1
          i64.xor
          local.get $b2
          i64.and
          i64.xor
          local.set $a0
          local.get $b1
          local.get $b2
          i64.const -1
          i64.xor
          local.get $b3
          i64.and
          i64.xor
          local.set $a1
          local.get $b2
          local.get $b3
          i64.const -1
          i64.xor
          local.get $b4
          i64.and
          i64.xor
          local.set $a2
          local.get $b3
          local.get $b4
          i64.const -1
          i64.xor
          local.get $b0
          i64.and
          i64.xor
          local.set $a3
          local.get $b4
          local.get $b0
          i64.const -1
          i64.xor
          local.get $b1
          i64.and
          i64.xor
          local.set $a4
          local.get $b5
          local.get $b6
          i64.const -1
          i64.xor
          local.get $b7
          i64.and
          i64.xor
          local.set $a5
          local.get $b6
          local.get $b7
          i64.const -1
          i64.xor
          local.get $b8
          i64.and
          i64.xor
          local.set $a6
          local.get $b7
          local.get $b8
          i64.const -1
          i64.xor
          local.get $b9
          i64.and
          i64.xor
          local.set $a7
          local.get $b8
          local.get $b9
          i64.const -1
          i64.xor
          local.get $b5
          i64.and
          i64.xor
          local.set $a8
          local.get $b9
          local.get $b5
          i64.const -1
          i64.xor
          local.get $b6
          i64.and
          i64.xor
          local.set $a9
          local.get $b10
          local.get $b11
          i64.const -1
          i64.xor
          local.get $b12
          i64.and
          i64.xor
          local.set $a10
          local.get $b11
          local.get $b12
          i64.const -1
          i64.xor
          local.get $b13
          i64.and
          i64.xor
          local.set $a11
          local.get $b12
          local.get $b13
          i64.const -1
          i64.xor
          local.get $b14
          i64.and
          i64.xor
          local.set $a12
          local.get $b13
          local.get $b14
          i64.const -1
          i64.xor
          local.get $b10
          i64.and
          i64.xor
          local.set $a13
          local.get $b14
          local.get $b10
          i64.const -1
          i64.xor
          local.get $b11
          i64.and
          i64.xor
          local.set $a14
          local.get $b15
          local.get $b16
          i64.const -1
          i64.xor
          local.get $b17
          i64.and
          i64.xor
          local.set $a15
          local.get $b16
          local.get $b17
          i64.const -1
          i64.xor
          local.get $b18
          i64.and
          i64.xor
          local.set $a16
          local.get $b17
          local.get $b18
          i64.const -1
          i64.xor
          local.get $b19
          i64.and
          i64.xor
          local.set $a17
          local.get $b18
          local.get $b19
          i64.const -1
          i64.xor
          local.get $b15
          i64.and
          i64.xor
          local.set $a18
          local.get $b19
          local.get $b15
          i64.const -1
          i64.xor
          local.get $b16
          i64.and
          i64.xor
          local.set $a19
          local.get $b20
          local.get $b21
          i64.const -1
          i64.xor
          local.get $b22
          i64.and
          i64.xor
          local.set $a20
          local.get $b21
          local.get $b22
          i64.const -1
          i64.xor
          local.get $b23
          i64.and
          i64.xor
          local.set $a21
          local.get $b22
          local.get $b23
          i64.const -1
          i64.xor
          local.get $b24
          i64.and
          i64.xor
          local.set $a22
          local.get $b23
          local.get $b24
          i64.const -1
          i64.xor
          local.get $b20
          i64.and
          i64.xor
          local.set $a23
          local.get $b24
          local.get $b20
          i64.const -1
          i64.xor
          local.get $b21
          i64.and
          i64.xor
          local.set $a24
          local.get $a0
          local.get $r
          i64.load offset=200
          i64.xor
          local.set $a0
          local.get $r
          i32.const 8
          i32.add
          local.tee $r
          i32.const 192
          i32.ne
          br_if 0 (;@2;)
        end
        local.get $p
        i32.const 136
        i32.add
        local.set $p
        br 0 (;@1;)
      end
    end
    i32.const 0
    local.get $a0
    i64.store
    i32.const 0
    local.get $a1
    i64.store offset=8
    i32.const 0
    local.get $a2
    i64.store offset=16
    i32.const 0
    local.get $a3
    i64.store offset=24
    local.get $mode
    i32.const 2
    i32.and
    if ;; @0
      i32.const 0
      local.get $a4
      i64.store offset=32
      i32.const 0
      local.get $a5
      i64.store offset=40
      i32.const 0
      local.get $a6
      i64.store offset=48
      i32.const 0
      local.get $a7
      i64.store offset=56
      i32.const 0
      local.get $a8
      i64.store offset=64
      i32.const 0
      local.get $a9
      i64.store offset=72
      i32.const 0
      local.get $a10
      i64.store offset=80
      i32.const 0
      local.get $a11
      i64.store offset=88
      i32.const 0
      local.get $a12
      i64.store offset=96
      i32.const 0
      local.get $a13
      i64.store offset=104
      i32.const 0
      local.get $a14
      i64.store offset=112
      i32.const 0
      local.get $a15
      i64.store offset=120
      i32.const 0
      local.get $a16
      i64.store offset=128
      i32.const 0
      local.get $a17
      i64.store offset=136
      i32.const 0
      local.get $a18
      i64.store offset=144
      i32.const 0
      local.get $a19
      i64.store offset=152
      i32.const 0
      local.get $a20
      i64.store offset=160
      i32.const 0
      local.get $a21
      i64.store offset=168
      i32.const 0
      local.get $a22
      i64.store offset=176
      i32.const 0
      local.get $a23
      i64.store offset=184
      i32.const 0
      local.get $a24
      i64.store offset=192
    end
  )
  (data (i32.const 200)
    "\01\00\00\00\00\00\00\00"
    "\82\80\00\00\00\00\00\00"
    "\8a\80\00\00\00\00\00\80"
    "\00\80\00\80\00\00\00\80"
    "\8b\80\00\00\00\00\00\00"
    "\01\00\00\80\00\00\00\00"
    "\81\80\00\80\00\00\00\80"
    "\09\80\00\00\00\00\00\80"
    "\8a\00\00\00\00\00\00\00"
    "\88\00\00\00\00\00\00\00"
    "\09\80\00\80\00\00\00\00"
    "\0a\00\00\80\00\00\00\00"
    "\8b\80\00\80\00\00\00\00"
    "\8b\00\00\00\00\00\00\80"
    "\89\80\00\00\00\00\00\80"
    "\03\80\00\00\00\00\00\80"
    "\02\80\00\00\00\00\00\80"
    "\80\00\00\00\00\00\00\80"
    "\0a\80\00\00\00\00\00\00"
    "\0a\00\00\80\00\00\00\80"
    "\81\80\00\80\00\00\00\80"
    "\80\80\00\00\00\00\00\80"
    "\01\00\00\80\00\00\00\00"
    "\08\80\00\80\00\00\00\80"
  )
)
